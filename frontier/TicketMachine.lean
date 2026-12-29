import TicketBoot

/-! # Ticket enumeration by one fixed instruction list

A worker sees the two field words and its full row of digits at a
single program location. All counter transitions, including those at
worker visits, are ordinary steps of the same deterministic program.
-/
namespace DFVS.Flat.TicketMachine
open Cslib.WordRAM Relocate
open TicketCore (R Held)
open TicketLoop (width Chain)
open Induce (Mem)
open Slots (Words WritesIn)
open RamTicket (Outer parser schedule)

def boot : Code R := widen TicketBoot.program 79

def shift (f : Cmd R) := instr id 16 (fun i => .halt i) f

def code (active : Bool) : Code R := boot ++ (TicketCore.code active).map shift

def program := code true
def quiet := code false
def worker := 542

theorem boot_length : boot.length = 16 := by rw [boot,widen,List.length_map]; rfl

theorem length : program.length = 555 := by
  rw [program,code,List.length_append,boot_length,List.length_map]
  have he := TicketCore.length
  unfold TicketCore.program at he
  rw [he]

def embed : Emb R R := ⟨id,id,fun _ _ => rfl,fun _ _ _ => rfl⟩
def moved (s : State R) := state embed 16 s

def start (h b : ℕ) (M : Mem) :=
  add ((TicketBoot.entry M h b).atPC 0) (fun _ : Fin 79 => 0)

def first (h b : ℕ) : Reg 76 := Fin.append ![3,16,2^h-1,2^(h+b)-1] (fun _ : Fin 72 => 0)

theorem place (a : Bool) : At (code a) 16 ((TicketCore.code a).map shift) := by
  have h := At.second boot ((TicketCore.code a).map shift)
  rw [boot_length] at h
  exact h

variable {S : Type} {h b w t : ℕ} {s z : State R}
  {M N : Mem} {x : Outer h b} {p : Profile h b} {L : List (Branch h b)}
  {stepW : S → Branch h b → S → Prop} {u v : S}

set_option maxHeartbeats 2000000 in
theorem launch (hw : width h b ≤ w) :
    Runs w quiet (start h b M)
      (moved (TicketCore.start (TicketBoot.installed M h b) h b 0 (first h b) (fun _ => 0))) 16 := by
  have go := lift_run (left 18 (fun _ : Fin 79 => 0)) (b := 0) (Q := quiet)
    (exit := fun i => .halt (Fin.castAdd 79 i)) (At.first _ _) (TicketBoot.run (M := M) hw)
  have he : state (left 18 (fun _ : Fin 79 => 0)) 0
      ((TicketBoot.ready (TicketBoot.installed M h b) h b).atPC 16) =
      moved (TicketCore.start (TicketBoot.installed M h b) h b 0 (first h b) (fun _ => 0)) := by
    unfold moved state
    apply congrArg (State.mk 16)
    refine Data.ext ?_ rfl
    funext j
    fin_cases j <;> rfl
  rw [he] at go
  exact go

theorem apart (j : ℕ) (ne : j ≠ worker) : quiet[j]? = program[j]? := by
  rw [quiet,program,code,code]
  by_cases h : j < boot.length
  · rw [List.getElem?_append_left h,List.getElem?_append_left h]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
    List.getElem?_map,List.getElem?_map,boot_length]
  exact congrArg (Option.map shift) (TicketCore.apart _ (by
    rw [boot_length] at h
    unfold worker at ne
    unfold TicketCore.worker
    omega))

theorem closed (go : Next w quiet s z) : s.pc ≠ worker ∧ Next w program s z := by
  have ne : s.pc ≠ worker := by
    intro e
    have get : quiet[s.pc]? = some (.halt 0) := by
      rw [e]
      have h : TicketCore.quiet[TicketCore.worker]? = some (.halt 0) :=
        TicketCore.atInner false 0 _ rfl
      unfold TicketCore.quiet at h
      exact place false TicketCore.worker _ (by rw [List.getElem?_map,h]; rfl)
    unfold Next at go
    rw [step_halt get] at go
    contradiction
  unfold Next step at go
  rw [apart _ ne] at go
  exact ⟨ne,go⟩

/-- The disabled code halts at the worker position. Only a call
constructor can therefore execute a reset at that location. -/
inductive Walk (w : ℕ) (stepW : S → Branch h b → S → Prop) :
    State R → State R → S → List (Branch h b) → S → ℕ → Prop where
  | pass {s z : State R} {t : ℕ} {u : S} (go : Runs w quiet s z t) :
      Walk w stepW s z u [] u t
  | call {s z : State R} {u v : S} {x : Outer h b} {p : Profile h b} {a : p.Ticket}
      (pc : s.pc = worker) (digits : Held 0 s.data.mem x) (hit : (parser x).val = some p)
      (row : Block.HoldsList (TicketLoop.data 0 h) ((TicketDigits.layout p).encode a) s.data.mem)
      (profile : TicketCore.Record 0 s.data p) (work : stepW u ⟨p,a⟩ v) (go : Next w program s z) :
      Walk w stepW s z u [⟨p,a⟩] v 1
  | seq {s z y : State R} {u v r : S} {A B : List (Branch h b)} {t k : ℕ}
      (a : Walk w stepW s z u A v t) (c : Walk w stepW z y v B r k) :
      Walk w stepW s y u (A++B) r (t+k)

theorem Walk.runs (tr : Walk w stepW s z u L v t) : Runs w program s z t := by
  induction tr with
  | pass go =>
    induction go with
    | refl => exact .refl _
    | tail _ _ _ _ edge ih => exact .tail _ _ _ _ ih (closed edge).2
  | call _ _ _ _ _ _ go => exact .single go
  | seq _ _ ih it => exact ih.trans it

theorem attach (tr : TicketCore.Walk w 0 h b s z L t) (ch : Chain stepW u L v) :
    Walk w stepW (moved s) (moved z) u L v t := by
  induction tr generalizing u v with
  | pass go =>
    cases ch
    exact .pass (lift_run embed (exit := fun i => .halt i) (place false) go)
  | call pc held hit row record go =>
    refine .call ?_ held hit row record ch.single ?_
    · change 16+_ = _
      rw [pc]
      rfl
    exact lift_next embed (fun i => .halt i)
      (fun f h => place true _ _ (by unfold TicketCore.program at h; rw [List.getElem?_map,h]; rfl)) go
  | seq _ _ left right =>
    obtain ⟨_,a,c⟩ := ch.split
    exact (left a).seq (right c)

def cost (h b : ℕ) := 16+TicketCore.clock h b

structure Computed (w : ℕ) (stepW : S → Branch h b → S → Prop) (M N : Mem)
    (u v : S) : Prop where
  words : Words w N
  frame : WritesIn M N 0 (ParsedLoop.limit 0 h b)
  initial : (start h b M).data.Bounded w
  trace : ∃ s t, Walk w stepW (start h b M) s u (schedule h b) v t ∧ s.data.mem = N ∧
    step w program s = .halt 1 ∧ t+1 ≤ cost h b

theorem Computed.halt (tr : Computed w stepW M N u v) :
    ∃ t ≤ cost h b, run w program (cost h b) (start h b M) = some (1,t) := by
  obtain ⟨_,s,go,_,done,le⟩ := tr.trace
  exact ⟨s+1,le,run_mono (Executes.of_runs go.runs (Executes.halt done)).run_eq le⟩

theorem execute (hw : width h b ≤ w) (hm : Words w M) (ch : Chain stepW u (schedule h b) v) :
    ∃ N, Computed w stepW M N u v := by
  obtain ⟨N,tr⟩ := TicketCore.execute (i := 0) (h := h) (b := b)
    ((Nat.le_add_right _ 2).trans hw) ((ParsedLoop.room h b).mono hw) hm
  obtain ⟨P,Q,init,copy,loop⟩ := tr.trace
  obtain rfl := TicketBoot.installed_eq init copy
  obtain ⟨s,t,walk,mem,done,le⟩ := loop (first h b) (fun _ => 0)
  have startRun := launch (M := M) hw
  have go := (Walk.pass startRun).seq (attach walk ch)
  have fit : (start h b M).data.Bounded w :=
    Relocate.bounded (x := (TicketBoot.entry M h b).atPC 0) (TicketBoot.bounded hm hw)
      _ (fun _ => fits_zero _)
  refine ⟨N,tr.words,tr.frame,fit,moved s,16+t,go,mem,?_,by unfold cost; omega⟩
  obtain ⟨j,hj,hv⟩ := exit_code done
  unfold TicketCore.program at hj
  have pc : program[(moved s).pc]? = some (.halt j) :=
    place true _ _ (by rw [List.getElem?_map,hj]; rfl)
  rw [step_halt pc]
  exact congrArg Outcome.halt hv

theorem extend (ch : Chain stepW u (schedule h b) v) (P : Mem) (hm : Words (width h b) P) :
    ∃ Q, Computed (width h b) stepW P Q u v :=
  execute le_rfl hm ch

theorem search {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ} {q : ℕ}
    {d : Indexed.Data V} {W : Indexed.Mask V}
    (tr : TicketSearch.Computed q key d W b M N) (P : Mem)
    (hm : Words (width (d.card W).val b) P) :
    ∃ Q, Computed (width (d.card W).val b)
      (TicketLink.Step (h := (d.card W).val) (b := b) q key d W) P Q (M,none)
      (N,(d.disjoint W b).val) :=
  extend (TicketLink.scheduled tr) P hm

end DFVS.Flat.TicketMachine
