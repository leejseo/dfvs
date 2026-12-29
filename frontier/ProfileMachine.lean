import ProfileStart

/-! # Correctness and charges for the complete profile program -/
namespace DFVS.Flat.ProfileMachine
open Cslib.WordRAM
open Relocate
open Induce (Mem Writes)
open Slots (Words WritesIn)
open RamTicket (Outer parser)

variable {w h b i j u v : ℕ} {M N P : Mem}
  {p : Profile h b} {x : Outer h b}

def validExit : Cmd 68 → Bool
  | .halt i => decide (i = 0 ∨ i = 54)
  | _ => true

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem exitCheck : ProfileMachine.program.all validExit = true := by decide

def output (j : ℕ) : Option (Profile h b) → ℕ
  | none => 0
  | some p => j+(TicketSupply.supply p).val.length

def cost (x : Outer h b) := ProfileParse.cost h b +
  match (parser x).val with
  | none => 0
  | some p => 48 + ProfileScore.cost p.H + FuseStep.cost p

structure Computed (w i j u v : ℕ) (M N : Mem) (x : Outer h b) : Prop where
  words : Words w N
  initial : (start M h b i j u v).data.Bounded w
  trace : ∃ s t, Runs w program (start M h b i j u v) s t ∧ s.data.mem = N ∧
    step w program s = .halt (output j (parser x).val) ∧
    program[s.pc]? = some (.halt (if (parser x).val.isSome then 54 else 0)) ∧ t+1 ≤ cost x ∧
    ∀ p, (parser x).val = some p →
      s.data.regs 13 = p.H ∧ s.data.regs 27 = levels p.H ∧ s.data.regs 25 = p.r

theorem Computed.halt (tr : Computed w i j u v M N x) :
    ∃ t ≤ cost x, run w program (cost x) (start M h b i j u v) =
      some (output j (parser x).val,t) := by
  obtain ⟨_,s,go,_,endrun,_,le,_⟩ := tr.trace
  exact ⟨s+1,le,run_mono (Executes.of_runs go (Executes.halt endrun)).run_eq le⟩

theorem fail (tr : ProfileParse.Parsed w i u v M N x) (hj : Fits w j)
    (bad : (parser x).val = none) : Computed w i j u v M N x := by
  refine ⟨tr.words,bounded tr hj,?_⟩
  rw [cost,bad]
  obtain ⟨s,n,go,mem,stop,pc,le⟩ := reject tr j bad
  exact ⟨s,n,go,mem,stop,pc,le,by simp⟩

theorem prefixRun (tr : ProfileParse.Parsed w i u v M P x) (hit : (parser x).val = some p)
    (score : ProfileScore.Selected w u P p) (j : ℕ) :
    ∃ y t, Runs w first
        (add (add ((ProfileParse.entry M h b i u v).atPC 0) (fixed h u v j))
          (fun _ : Fin 16 => 0)) y t ∧
      first[y.pc]? = some (.halt 25) ∧ y.data.mem = P ∧
      (∀ i, (rowArgs i).read y.data.regs =
        (FuseStep.start P h j u v p.H (levels p.H) p.r (fun _ => 0)).data.regs i) ∧
      t+1 ≤ ProfileParse.cost h b + 16 + ProfileScore.cost p.H := by
  obtain ⟨a,l,t,mem,ct,_,_,_,le,go,endrun⟩ := tr.trace
  have hc := ct.trans (ProfileParse.accepted tr.left tr.right hit).1
  rw [hit] at endrun
  have pc := ((exit_index a endrun).resolve_left (fun e => Nat.one_ne_zero e.1)).2
  obtain ⟨s,k,ms,hi,hr,_,lk,hs,_⟩ := score.trace
  let saved := fixed h u v j
  let z := fun _ : Fin 16 => 0
  have parse : Runs w fields _ _ t := widen_run go saved
  have parseEnd : fields[(add (a.atPC l) saved).pc]? = some (.halt 1) :=
    widen_halt (P := FieldScan.program) (y := a.atPC l) pc saved
  have walk := chain_run (a := (ProfileScore.entry P u p.H).atPC 0) runScore scoreArgs parse parseEnd rfl z rfl mem
    (scoreInput _ _ _ _ _ a hc) score.initial hs
  have done : first[(middle h u v j a l s).pc]? = some (.halt 25) :=
    chain_halt (Q := ProfileScore.program) (d := s.atPC 34) (j := 5)
      runScore scoreArgs (add (a.atPC l) saved) fields rfl
  exact ⟨middle h u v j a l s,t+1+16+k,walk,done,ms,
    rowInput j u v l a s hc (hi.trans (RamTicket.prepare p).val.levels_eq)
      (hr.trans (RamTicket.prepare p).val.offset_eq),by omega⟩

theorem accept (tr : ProfileParse.Parsed w i u v M P x) (hit : (parser x).val = some p)
    (score : ProfileScore.Selected w u P p) (fill : FuseStep.Filled w j u v P N p)
    (hj : Fits w j) : Computed w i j u v M N x := by
  obtain ⟨y,t,go,stop,mem,args,le⟩ := prefixRun tr hit score j
  obtain ⟨s,k,run,ms,endrun,lk⟩ := fill.trace (fun _ => 0)
  have bounded' := fill.init (fun _ => 0) (fun _ => fits_zero _)
  have walk := chain_run runRows rowArgs go stop rfl (fun _ : Fin 32 => 0) rfl mem
    args bounded' run
  have halt := chain_stop runRows rowArgs y first endrun
  obtain ⟨m,he,_⟩ := exit_code endrun
  have endpc : program[(resume y first s).pc]? = some (.halt (Fin.natAdd 36 m)) :=
    chain_halt runRows rowArgs y first he
  have hx := (show Fin.natAdd 36 m = 0 ∨ Fin.natAdd 36 m = (54 : Fin 68)
    from by
      have t := List.all_eq_true.mp exitCheck _ (List.mem_of_getElem? endpc)
      exact of_decide_eq_true t)
  have hreg : Fin.natAdd 36 m = (54 : Fin 68) := hx.resolve_left (by
    intro e
    have he := congrArg Fin.val e
    simp at he)
  rw [hreg] at endpc
  refine ⟨fill.words,bounded tr hj,?_⟩
  simp only [cost,hit]
  refine ⟨_,t+1+32+k,walk,ms,halt,endpc,?_,?_⟩
  · change t+1+32+k+1 ≤ ProfileParse.cost h b + (48+ProfileScore.cost p.H+FuseStep.cost p)
    omega
  intro p' e
  cases e
  exact ⟨args 4,args 5,args 6⟩

def Post (w i j u v : ℕ) (M N : Mem) (x : Outer h b) : Prop :=
  ∃ P, ProfileParse.Parsed w i u v M P x ∧
    match (parser x).val with
    | none => N = P
    | some p => Writes P j (TicketSupply.supply p).val N

theorem execute (hw : RamTicket.wordBits h b ≤ w) (hm : Words w M)
    (hi : i+2 ≤ j) (hu : j+TicketLoop.cells h ≤ u)
    (hv : u+h ≤ v) (hf : Fits w (v+(h+b)+1))
    (held : Block.HoldsList i [x.1.val,x.2.val] M) :
    ∃ N, Computed w i j u v M N x ∧ Post w i j u v M N x ∧ WritesIn M N j (v+(h+b)) := by
  obtain ⟨P,tr⟩ := ProfileParse.execute (x := x) hm (by omega) hv hf held
  have hj := hf.of_le (show j ≤ v+(h+b)+1 by omega)
  cases hit : (parser x).val with
  | none =>
    exact ⟨P,fail tr hj hit,⟨P,tr,by rw [hit]⟩,tr.frame.widen (by omega) le_rfl⟩
  | some p =>
    have hr := tr.rows hit
    have ht := p.ht
    have score := ProfileScore.execute hw tr.words (hf.of_le (by omega : u+p.H ≤ _)) hr
    have sep : j+(TicketSupply.supply p).val.length ≤ u := by
      rw [TicketSupply.supply_val]
      exact (Nat.add_le_add_left (TicketDigits.cells_le p) _).trans hu
    obtain ⟨N,fill⟩ := FuseStep.execute hw tr.words (hf.of_le (by omega : v+p.H ≤ _))
      (by omega : u ≤ v) hr sep
    refine ⟨N,accept tr hit score fill hj,⟨P,tr,?_⟩,?_⟩
    · rw [hit]
      exact fill.writes
    intro k hk
    exact (fill.writes.away k (by omega)).trans (tr.frame k (by omega))

end DFVS.Flat.ProfileMachine
