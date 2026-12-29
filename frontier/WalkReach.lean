import WalkBuild
import NetFlow

/-!
# Reachability from one zero-budget search

The wire array is the walk network. A zero assignment and a forward
run put marks at the inherited keys of the original nodes. The last
program reads those parent words directly and writes their positivity
bits to bank zero. The search no longer needs the initial seed bank.
-/
namespace DFVS.Flat.WalkReach
open Cslib.WordRAM
open Cut.Net (orig)
open Induce (Mem)
open Slots (Words GraphAt BankAt WritesIn Keep width stride)
open Pivot (base)
open NetBuild (wireBase)
open Indexed (Mask Code)
open private preserve from NetFlow

variable {V : Type} {d : Indexed.Data V} {a : V → ℕ} {S X R : Mask V}
  {M N : Mem} {w q b i e u v x : ℕ}

/-- Read the parent at b plus the key. A positive parent writes one,
including when the actual parent is represented by a pointer. -/
def program : Program .standard 8 := [
  .branch (.eq 3 4) 10, .op (.load 6 3), .op (.bin .add 3 3 2),
  .op (.bin .add 7 5 6), .op (.load 7 7),
  .branch (.eq 7 0) 8, .op (.store 6 1), .jump 0,
  .op (.store 6 0), .jump 0, .halt 0]

theorem fixed : program.length = 11 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def bank (M : Mem) (i e b u x : ℕ) : Data 8 := ⟨![0,1,2,i,e,b,u,x],M⟩

def entry (M : Mem) (q b : ℕ) (d : Indexed.Data V) : State 8 :=
  ⟨0,bank M (8*q) (8*q+2*d.vs.length) b 0 0⟩

def readCost (d : Indexed.Data V) := 8*d.vs.length+2

private theorem op {pc n : ℕ} {s t : Data 8} {z : State 8} {o : Op .standard 8}
    (hp : program[pc]? = some (.op o)) (he : o.eval w s = some t)
    (h : Runs w program ⟨pc+1,t⟩ z n) : Runs w program ⟨pc,s⟩ z (n+1) :=
  h.head _ _ _ _ (step_op (s := ⟨pc,s⟩) hp he)

private theorem mark (r : Bool) (h : 0 < x ↔ r = true) :
    Runs w program ⟨5,bank M i e b u x⟩
      ⟨0,bank (Function.update M u r.toNat) i e b u x⟩ 3 := by
  cases r with
  | false =>
    have eq : x = 0 := by simp at h; exact h
    refine .head _ ⟨8,bank M i e b u x⟩ _ _ ?_ ?_
    · unfold Next
      rw [step_branch (s := ⟨5,bank M i e b u x⟩) (c := .eq 7 0) (t := 8) rfl,
        if_pos (show (Cond.eq 7 0).Holds (bank M i e b u x) from eq)]
    refine op (o := .store 6 0) (t := bank (Function.update M u 0) i e b u x) rfl rfl ?_
    exact .single (step_jump (t := 0) rfl)
  | true =>
    have ne : x ≠ 0 := (h.mpr rfl).ne'
    refine .head _ ⟨6,bank M i e b u x⟩ _ _ ?_ ?_
    · unfold Next
      rw [step_branch (s := ⟨5,bank M i e b u x⟩) (c := .eq 7 0) (t := 8) rfl,
        if_neg (show ¬(Cond.eq 7 0).Holds (bank M i e b u x) from ne)]
    refine op (o := .store 6 1) (t := bank (Function.update M u 1) i e b u x) rfl rfl ?_
    exact .single (step_jump (t := 0) rfl)

private theorem record (r : Bool) (hi : i+2 ≤ e) (hw : Fits w e) (hb : Fits w (b+u))
    (hk : M i = u) (h : 0 < M (b+u) ↔ r = true) :
    Runs w program ⟨0,bank M i e b v x⟩
      ⟨0,bank (Function.update M u r.toNat) (i+2) e b u (M (b+u))⟩ 8 := by
  refine .head _ ⟨1,bank M i e b v x⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (s := ⟨0,bank M i e b v x⟩) (c := .eq 3 4) (t := 10) rfl,
      if_neg (show ¬(Cond.eq 3 4).Holds (bank M i e b v x) from (show i ≠ e by omega))]
  refine op (o := .load 6 3) (t := bank M i e b u x) rfl ?_ ?_
  · rw [Op.eval_load,← hk]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  refine op (o := .bin .add 3 3 2) (t := bank M (i+2) e b u x) rfl ?_ ?_
  · change Data.put w (bank M i e b u x) 3 (i+2) = _
    rw [Data.put_of_fits (hw.of_le hi)]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  refine op (o := .bin .add 7 5 6) (t := bank M (i+2) e b u (b+u)) rfl ?_ ?_
  · change Data.put w (bank M (i+2) e b u x) 7 (b+u) = _
    rw [Data.put_of_fits hb]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  refine op (o := .load 7 7) (t := bank M (i+2) e b u (M (b+u))) rfl ?_ (mark r h)
  rw [Op.eval_load]
  apply congrArg some
  refine Data.ext ?_ rfl
  funext r; fin_cases r <;> rfl

private theorem scan (L : List V) (hn : Keys.Names a q) (nd : L.Nodup)
    (hi : q ≤ i) (he : i+2*L.length = e) (hb : q ≤ b) (hw : Fits w e) (hf : Fits w (b+q))
    (hr : Block.HoldsList i (Induce.words a (Induce.diag L)) M)
    (hm : ∀ z, 0 < M (b+a z) ↔ R z = true) :
    ∃ N u' x', Runs w program ⟨0,bank M i e b u x⟩ ⟨10,bank N e e b u' x'⟩ (8*L.length+1) ∧
      (∀ v ∈ L, N (a v) = (R v).toNat) ∧
      ∀ l, (∀ z ∈ L, l ≠ a z) → N l = M l := by
  induction L generalizing M i u x with
  | nil =>
    have : i = e := by simpa using he
    subst i
    refine ⟨M,u,x,.single ?_,by simp,fun _ _ => rfl⟩
    unfold Next
    rw [step_branch (c := .eq 3 4) (t := 10) rfl,if_pos (by rfl)]
  | cons z L ih =>
    obtain ⟨nz,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨hk,_,tail⟩ :=
      (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    rw [List.length_cons] at he
    have hz := hn.lt z
    have go := record (v := u) (x := x) (b := b) (R z) (by omega) hw (hf.of_le (by omega)) hk (hm z)
    let P := Function.update M (a z) (R z).toNat
    have ht := tail.frame (mem' := P) fun l hl _ => Function.update_of_ne (by omega) _ _
    have hm' (v : V) : 0 < P (b+a v) ↔ R v = true := by
      unfold P
      rw [Function.update_of_ne (by omega)]
      exact hm v
    obtain ⟨N,u',x',run,out,fr⟩ := ih (i := i+2) (u := a z) (x := M (b+a z))
      nd (by omega) (by omega) ht hm'
    refine ⟨N,u',x',?_,?_,?_⟩
    · rw [List.length_cons,show 8*(L.length+1)+1 = 8+(8*L.length+1) by omega]
      exact go.trans run
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|hv
      · rw [fr (a v) (fun y hy eq => nz (hn.inj eq ▸ hy))]
        exact Function.update_self _ _ _
      exact out v hv
    · intro l hl
      rw [fr l (fun z h => hl z (List.mem_cons_of_mem _ h))]
      exact Function.update_of_ne (hl z (by simp)) _ _

structure Stored (w q b : ℕ) (M N : Mem) (a : V → ℕ) (d : Indexed.Data V) (R : Mask V) : Prop where
  words : Words w N
  frame : WritesIn M N 0 q
  graph : GraphAt N a d (8*q)
  result : BankAt N a R 0
  initial : (entry M q b d).data.Bounded w
  trace : ∃ z : Data 8, Runs w program (entry M q b d) ⟨10,z⟩ (8*d.vs.length+1) ∧ z.mem = N
  halt : run w program (readCost d) (entry M q b d) = some (0,readCost d)

theorem Stored.bounded (h : Stored w q b M N a d R) {r : State 8} {t : ℕ}
    (hr : Runs w program (entry M q b d) r t) : r.data.Bounded w :=
  hr.bounded h.initial

theorem extract (hd : d.Valid) (hn : Keys.Names a q) (hv : d.vol ≤ q)
    (hm : Words w M) (hg : GraphAt M a d (8*q))
    (hb : 14*q ≤ b) (hw : Fits w (b+q))
    (hr : ∀ v, 0 < M (b+a v) ↔ R v = true) :
    ∃ N, Stored w q b M N a d R := by
  unfold Indexed.Data.vol at hv
  let e := 8*q+2*d.vs.length
  have he : Fits w e := hw.of_le (by unfold e; omega)
  have initial : (entry M q b d).data.Bounded w := by
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> apply hw.of_le <;> simp [entry,bank] <;> omega
  obtain ⟨N,u,x,go,out,fr⟩ := scan (u := 0) (x := 0) d.vs hn hd.verts.nodup
    (by omega) rfl (by omega) he hw hg.diagonal hr
  have frame : WritesIn M N 0 q := fun l h => fr l (fun v _ => by have := hn.lt v; omega)
  have stop : step w program ⟨10,bank N e e b u x⟩ = .halt 0 :=
    step_halt (i := 0) (s := ⟨10,bank N e e b u x⟩) rfl
  exact ⟨N,(go.bounded initial).2,frame,
    Block.HoldsList.frame hg (fun l lo _ => frame _ (.inr (by omega))),
    fun v => out v (hd.verts.all v),initial,⟨_,go,rfl⟩,
    (Executes.of_runs go (Executes.halt stop)).run_eq⟩


variable [Fintype V]

def charge (d : Indexed.Data V) :=
  WalkBuild.cost d + FlowReverse.zeroCost d.wires.val +
    FlowCall.cost d.nodes.val d.wires.val 0 + readCost d

theorem charge_eq (d : Indexed.Data V) :
    charge d = 730*d.vs.length+121*d.es.length+374 := by
  rw [charge,WalkBuild.cost_eq,FlowReverse.zeroCost_eq,FlowCall.cost_eq,d.nodes_length,
    d.wires_length,readCost]
  omega

theorem charge_vol (d : Indexed.Data V) : charge d ≤ 730*d.vol := by
  rw [charge_eq,Indexed.Data.vol]; omega

variable [DecidableEq V]

theorem charge_le (d : Indexed.Data V) (S X : Mask V) :
    charge d ≤ 19*(d.reach S X).time := by
  rw [charge_eq,WalkBuild.reach_time]; omega

structure Computed (q : ℕ) (M N : Mem) (a : V → ℕ) (d : Indexed.Data V) (S X : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N a d (8*q)
  keep : Keep M N (stride q) (42*(q*q))
  result : BankAt N a (d.reach S X).val 0
  trace : ∃ A P ok z,
    WalkBuild.Built q M A a d S X ∧
    NetFlow.Forward q A P a d (d.walkNet S X) 0 0 ok z ∧
    (∀ u, 0 < P (base q+20*q+NetNodes.key q a u) ↔ (z.parent u).isSome = true) ∧
    (d.reach S X).val = (fun v => (z.parent (orig v)).isSome) ∧
    Stored (width q) q (base q+20*q) P N a d (d.reach S X).val

theorem execute (hd : d.Valid) (hn : Keys.Names a q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M a d (8*q)) (S X : Mask V) :
    ∃ N, Computed q M N a d S X := by
  let g := d.walkNet S X
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have small := hv
  unfold Indexed.Data.vol at small
  have nv : d.nodes.val.length ≤ 2*q := by rw [d.nodes_length]; omega
  have nw : d.wires.val.length+1 ≤ 4*q := by rw [d.wires_length]; omega
  have stop : wireBase q+3*d.wires.val.length ≤ base q+16*q := by unfold wireBase; omega
  have fit : Fits (width q) (base q+40*q+(2*q+2)+12*d.wires.val.length+d.nodes.val.length) :=
    hi.of_le (by omega)
  obtain ⟨A,h⟩ := WalkBuild.execute hd hn hv hm hg S X
  obtain ⟨B,clear⟩ := FlowReverse.zero d.wires.val h.words
    (fb := base q+16*q) (hi.of_le (by omega))
  obtain ⟨_,_,bn,bw⟩ := preserve (N := B) hv g h.graph h.nodes h.wires
    (fun i l => clear.frame i (.inl l))
  obtain ⟨rows,parent,ok,out,_⟩ :=
    RamFlow.reach_run g hd.nodes_enum hd.wires_enum (fun _ => 0) RamFlow.blank
  obtain ⟨P,call⟩ := FlowCall.execute (NetNodes.names hn) hd.nodes_enum hd.wires_enum
    clear.words bn bw clear.flow (par := base q+20*q) (b := base q+40*q)
    (by omega) (by omega) (by omega) (by omega) (by omega) fit
    (hi.of_le (by omega)) (fun _ => Nat.zero_le _) out
  obtain ⟨pg,pk,_,_⟩ := preserve (N := P) hv g h.graph h.nodes h.wires
    (fun i l => (call.frame i (.inl l)).trans (clear.frame i (.inl l)))
  have val : (d.reach S X).val = (fun v => (parent (orig v)).isSome) := by
    simp only [Indexed.Data.reach,Code.val_bind,Code.val_size,Code.val_clock,hd.materialize]
    change (fun v => ((RamFlow.run g d.nodes.val d.wires.val (fun _ => 0) 0
      RamFlow.blank).2.2.parent (orig v)).isSome) = _
    rw [out]
  have marks (v : V) : 0 < P (base q+20*q+a v) ↔ (d.reach S X).val v = true := by
    rw [val]
    exact call.marks (orig v)
  obtain ⟨N,n⟩ := extract hd hn hv call.words pg (b := base q+20*q) (by omega)
    (hi.of_le (by omega)) marks
  exact ⟨N,n.words,n.graph,(h.keep.trans pk).trans
      (n.frame.keep (.inr (by unfold stride; omega))),n.result,
    A,P,ok,⟨rows,fun _ => 0,parent⟩,h,⟨out,B,clear,call⟩,call.marks,val,n⟩

/-- The answer can be read directly at the original vertex keys. -/
theorem Computed.read (h : Computed q M N a d S X) :
    (fun v => decide (N (a v) = 1)) = (d.reach S X).val := by
  funext v
  have bit : N (a v) = ((d.reach S X).val v).toNat := h.result v
  rw [bit]
  cases (d.reach S X).val v <;> rfl

theorem Computed.reach (h : Computed q M N a d S X) (hd : d.Valid) :
    Indexed.read (fun v => decide (N (a v) = 1)) = Reach d.rel (Indexed.read X) (Indexed.read S) := by
  rw [h.read,hd.reach]

end DFVS.Flat.WalkReach
