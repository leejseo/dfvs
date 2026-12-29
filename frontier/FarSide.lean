import NetFlow
import FlowFee

/-!
# The farthest minimum side of a split network

On a successful query the reverse parent word of an original node is
positive exactly when that node can reach the sink. Truncated subtraction
from one converts the parent word, including a pointer, into the output bit.
-/
namespace DFVS.Flat.FarSide
open Cslib.WordRAM
open Induce (Mem)
open Slots (BankAt GraphAt Words WritesIn Keep width stride)
open Indexed (Mask Code)
open Cut.Net (orig)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {M N P : Mem}
  {w q p i e b j x y l : ℕ} {W S T U I D : Mask V}

/-- Registers 2 and 3 delimit the remaining diagonal pairs. Register 4
holds the reverse parent base. Register 5 stores the key, and register 6
holds successively the parent address, its value and the output bit. -/
def program : Program .standard 7 := [
  .branch (.eq 2 3) 8, .op (.load 5 2), .op (.bin .add 6 4 5), .op (.load 6 6),
  .op (.bin .sub 6 0 6), .op (.store 5 6), .op (.bin .add 2 2 1), .jump 0, .halt 0]

theorem fixed : program.length = 9 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def regs (M : Mem) (i e b x y : ℕ) : Data 7 :=
  ⟨![1,2,i,e,b,x,y],M⟩

def parent (q : ℕ) := Pivot.base q+24*q

def entry (M : Mem) (d : Indexed.Data V) (q : ℕ) : State 7 :=
  ⟨0,regs M (8*q) (8*q+2*d.vs.length) (parent q) 0 0⟩

def cost (d : Indexed.Data V) := 8*d.vs.length+2

private theorem visit (h : i+2 ≤ e) (hk : M i = j) (he : Fits w e) (hw : Fits w (b+j))
    (x y : ℕ) :
    let z := 1-M (b+j)
    Runs w program ⟨0,regs M i e b x y⟩
      ⟨0,regs (Function.update M j z) (i+2) e b j z⟩ 8 := by
  let z := 1-M (b+j)
  let A := Function.update M j z
  refine .head _ ⟨1,regs M i e b x y⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .eq 2 3) (t := 8) rfl,if_neg
      (show ¬(Cond.eq 2 3).Holds (regs M i e b x y) from show i ≠ e by omega)]
  refine .head _ ⟨2,regs M i e b j y⟩ _ _ ?_ ?_
  · refine step_op (s := ⟨1,regs M i e b x y⟩) (o := .load 5 2) rfl ?_
    rw [Op.eval_load]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> first | rfl | exact hk
  refine .head _ ⟨3,regs M i e b j (b+j)⟩ _ _ ?_ ?_
  · refine step_op (s := ⟨2,regs M i e b j y⟩) (o := .bin .add 6 4 5) rfl ?_
    change Data.put w (regs M i e b j y) 6 (b+j) = _
    rw [Data.put_of_fits hw]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  refine .head _ ⟨4,regs M i e b j (M (b+j))⟩ _ _ ?_ ?_
  · refine step_op (s := ⟨3,regs M i e b j (b+j)⟩) (o := .load 6 6) rfl ?_
    rw [Op.eval_load]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  refine .head _ ⟨5,regs M i e b j z⟩ _ _ ?_ ?_
  · refine step_op (s := ⟨4,regs M i e b j (M (b+j))⟩) (o := .bin .sub 6 0 6) rfl ?_
    change Data.put w (regs M i e b j (M (b+j))) 6 z = _
    rw [Data.put_of_fits (he.of_le (show z ≤ e by unfold z; omega))]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  refine .head _ ⟨6,regs A i e b j z⟩ _ _ ?_ ?_
  · exact step_op (s := ⟨5,regs M i e b j z⟩) (o := .store 5 6) rfl rfl
  refine .head _ ⟨7,regs A (i+2) e b j z⟩ _ _ ?_ ?_
  · refine step_op (s := ⟨6,regs A i e b j z⟩) (o := .bin .add 2 2 1) rfl ?_
    change Data.put w (regs A i e b j z) 2 (i+2) = _
    rw [Data.put_of_fits (he.of_le h)]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  exact .single (step_jump (t := 0) rfl)

private theorem scan (hn : Keys.Names key q) (lo : q ≤ i) (high : q ≤ b)
    (he : Fits w e) (hw : Fits w (b+q)) (vs : List V) (nd : vs.Nodup) (hi : i+2*vs.length = e)
    (hg : Block.HoldsList i (Induce.words key (Induce.diag vs)) M) (x y : ℕ) :
    ∃ N u v, Runs w program ⟨0,regs M i e b x y⟩ ⟨8,regs N e e b u v⟩ (8*vs.length+1) ∧
      (∀ t ∈ vs, N (key t) = 1-M (b+key t)) ∧
      ∀ j, (∀ t ∈ vs, j ≠ key t) → N j = M j := by
  induction vs generalizing i M x y with
  | nil =>
    have : i = e := by simpa using hi
    subst i
    refine ⟨M,x,y,.single ?_,by simp,fun _ _ => rfl⟩
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 8) rfl,if_pos (by rfl)]
  | cons v vs ih =>
    obtain ⟨hk,_,tail⟩ := (Block.holdsList_cons_iff.mp hg).imp_right Block.holdsList_cons_iff.mp
    obtain ⟨nv,nd⟩ := List.nodup_cons.mp nd
    rw [List.length_cons,Nat.mul_succ] at hi
    have hv := hn.lt v
    let z := 1-M (b+key v)
    let A := Function.update M (key v) z
    have more : Block.HoldsList (i+2) (Induce.words key (Induce.diag vs)) A :=
      tail.frame fun t l _ => Function.update_of_ne (by omega) _ _
    obtain ⟨N,u,r,rest,out,fr⟩ := ih (i := i+2) (by omega) nd (by omega) more (key v) z
    refine ⟨N,u,r,?_,?_,?_⟩
    · rw [List.length_cons,show 8*(vs.length+1)+1 = 8+(8*vs.length+1) by omega]
      exact (visit (b := b) (by omega) hk he (hw.of_le (by omega)) x y).trans rest
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · rw [fr (key t) (fun a h eq => nv (hn.inj eq ▸ h))]
        exact Function.update_self _ _ _
      rw [out t ht]
      unfold A
      rw [Function.update_of_ne (by omega)]
    · intro j ne
      rw [fr _ fun t h => ne t (List.mem_cons_of_mem _ h)]
      exact Function.update_of_ne (ne v (by simp)) _ _

structure Written (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  frame : WritesIn M N 0 q
  read : ∀ v, N (key v) = 1-M (parent q+key v)
  initial : (entry M d q).data.Bounded (width q)
  trace : ∃ u v, let e := 8*q+2*d.vs.length
    Runs (width q) program (entry M d q) ⟨8,regs N e e (parent q) u v⟩ (8*d.vs.length+1)
  halt : run (width q) program (cost d) (entry M d q) = some (1,cost d)

theorem Written.bounded (h : Written q M N key d) {s : State 7}
    (go : Runs (width q) program (entry M d q) s l) : s.data.Bounded (width q) :=
  go.bounded h.initial

theorem write (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) :
    ∃ N, Written q M N key d := by
  let e := 8*q+2*d.vs.length
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw : Fits (width q) (parent q+q) :=
    (NetMasks.room hq).of_le (by unfold parent Pivot.base; omega)
  have low : q ≤ parent q := by unfold parent; omega
  have he : Fits (width q) e := hw.of_le (by unfold e parent; unfold Indexed.Data.vol at hv; omega)
  have hi : (entry M d q).data.Bounded (width q) := by
    have hi : Fits (width q) (8*q) := he.of_le (by unfold e; omega)
    have hb : Fits (width q) (parent q) := hw.of_le (by omega)
    have h1 : Fits (width q) 1 := hi.of_le (by omega)
    have h2 : Fits (width q) 2 := hi.of_le (by omega)
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> first | exact fits_zero _ | exact h1 | exact h2 | exact hi | exact he | exact hb
  obtain ⟨N,u,v,go,out,fr⟩ := scan hn (show q ≤ 8*q by omega) low he hw d.vs hd.verts.nodup
    rfl hg.diagonal 0 0
  have frame : WritesIn M N 0 q := fun z hz =>
    fr z (fun t _ => by have := hn.lt t; omega)
  have halt : step (width q) program ⟨8,regs N e e (parent q) u v⟩ = .halt 1 :=
    step_halt (s := ⟨8,regs N e e (parent q) u v⟩) (i := 0) rfl
  exact ⟨N,(go.bounded hi).2,Block.HoldsList.frame hg (fun z l _ => frame z (.inr (by omega))),
    frame,fun v => out v (hd.verts.all v),hi,⟨u,v,go⟩,
    (Executes.of_runs go (Executes.halt halt)).run_eq⟩

def decode (M : Mem) (key : V → ℕ) (ok : Bool) : Option (Mask V) :=
  if ok then some (fun v => decide (M (key v) = 1)) else none

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem Written.result (h : Written q M N key d) {t : d.Tables}
    (ht : NetFlow.Tables q M key d t) : BankAt N key (fun v => !t.2.2 (orig v)) 0 := by
  intro v
  have he : 0 < M (parent q+key v) ↔ t.2.2 (orig v) = true := ht.dst (orig v)
  rw [Nat.add_zero,h.read]
  change 1-M (parent q+key v) = (!t.2.2 (orig v)).toNat
  cases hv : t.2.2 (orig v) with
  | false =>
    have hz : M (parent q+key v) = 0 := Nat.eq_zero_of_not_pos fun hi => by
      have := he.mp hi
      simp [hv] at this
    rw [hz]; rfl
  | true => exact Nat.sub_eq_zero_of_le (he.mpr hv)

theorem value (hd : d.Valid) (W S T U : Mask V) (p : ℕ) (I D : Mask V) :
    (d.query W S T U p I D).val =
      (d.flowTables W S T U p I D).val.map (fun t v => !t.2.2 (orig v)) := by
  rw [Indexed.Data.query,Code.val_bind]
  cases (d.flowTables W S T U p I D).val <;>
    simp only [Code.val_bind,Code.val_pure,hd.materialize,Option.map_none,Option.map_some]

theorem ok_eq (hd : d.Valid) (W S T U : Mask V) (p : ℕ) (I D : Mask V) :
    (d.query W S T U p I D).val.isSome = (d.flowTables W S T U p I D).val.isSome := by
  rw [value hd]
  simp

structure Computed (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W S T U : Mask V) (p : ℕ) (I D : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  keep : Keep M N (stride q) (42*(q*q))
  result : ∀ X, (d.query W S T U p I D).val = some X → BankAt N key X 0
  read : decode N key (d.flowTables W S T U p I D).val.isSome = (d.query W S T U p I D).val
  trace : ∃ P, NetFlow.Computed q M P key d W S T U p I D ∧
    (if (d.flowTables W S T U p I D).val.isSome then Written q P N key d else N = P)

theorem executeWide (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hp : p ≤ 2*q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (W S T U I D : Mask V) :
    ∃ N, Computed q M N key d W S T U p I D := by
  obtain ⟨P,flow⟩ := NetFlow.executeWide hd hn hv hp hm hg W S T U I D
  have eq := value hd W S T U p I D
  cases hz : (d.flowTables W S T U p I D).val with
  | none =>
    rw [hz,Option.map_none] at eq
    exact ⟨P,flow.words,flow.graph,flow.keep,by simp [eq],by rw [hz,eq]; rfl,
      P,flow,by rw [hz]; rfl⟩
  | some t =>
    rw [hz,Option.map_some] at eq
    obtain ⟨N,h⟩ := write hd hn hv flow.words flow.graph
    have bits := h.result (flow.payload t hz)
    refine ⟨N,h.words,h.graph,flow.keep.trans (h.frame.keep (.inr (by unfold stride; omega))),
      ?_,?_,P,flow,?_⟩
    · intro X hx
      rw [← Option.some.inj (eq.symm.trans hx)]
      exact bits
    · rw [hz,eq]
      change some (fun v => decide (N (key v) = 1)) = some (fun v => !t.2.2 (orig v))
      apply congrArg some
      funext v
      have hv : N (key v) = (!t.2.2 (orig v)).toNat := bits v
      rw [hv]
      cases t.2.2 (orig v) <;> rfl
    · rw [hz]
      exact h

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hp : p ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (W S T U I D : Mask V) :
    ∃ N, Computed q M N key d W S T U p I D :=
  executeWide hd hn hv (by omega) hm hg W S T U I D

/-- On failure the forward machine ends the query. No additional
words are read from the reverse parent bank. -/
theorem Computed.failure (h : Computed q M N key d W S T U p I D)
    (hz : (d.query W S T U p I D).val = none) :
    ∃ X k z, NetBuild.Built q M X key d W S T U p I D ∧
      NetFlow.Forward q X N key d (d.net W S T U p I D) p k false z := by
  have ok : (d.flowTables W S T U p I D).val.isSome = false := by
    have := h.read.trans hz
    cases he : (d.flowTables W S T U p I D).val.isSome
    · rfl
    simp [decode,he] at this
  obtain ⟨P,flow,endp⟩ := h.trace
  rw [ok,if_neg (by decide)] at endp
  obtain ⟨X,Y,k,b,z,built,forward,hb,rev⟩ := flow.trace
  rw [ok] at hb
  subst b
  rw [if_neg (by decide)] at rev
  rw [endp,rev]
  exact ⟨X,k,z,built,forward⟩

theorem Computed.success (h : Computed q M N key d W S T U p I D)
    {A : Mask V} (hz : (d.query W S T U p I D).val = some A) :
    ∃ X Y P k z, NetBuild.Built q M X key d W S T U p I D ∧
      NetFlow.Forward q X Y key d (d.net W S T U p I D) p k true z ∧
      NetFlow.Backward q Y P key d (d.net W S T U p I D) z.flow ∧
      Written q P N key d ∧ BankAt N key A 0 := by
  have ok : (d.flowTables W S T U p I D).val.isSome = true := by
    have := h.read.trans hz
    cases he : (d.flowTables W S T U p I D).val.isSome
    · simp [decode,he] at this
    rfl
  obtain ⟨P,flow,endp⟩ := h.trace
  rw [ok,if_pos rfl] at endp
  obtain ⟨X,Y,k,b,z,built,forward,hb,rev⟩ := flow.trace
  rw [ok] at hb
  subst b
  rw [if_pos rfl] at rev
  exact ⟨X,Y,P,k,z,built,forward,rev,endp,h.result _ hz⟩

theorem Computed.far (h : Computed q M N key d W S T U p I D) (hd : d.Valid) :
    (decode N key (d.flowTables W S T U p I D).val.isSome).map Indexed.read =
      Cut.farQuery d.rel (Indexed.read W) (Indexed.read S) (Indexed.read T)
        (Indexed.read U) p (Indexed.read I) (Indexed.read D) := by
  rw [h.read]
  exact hd.query_val W S T U p I D

variable (d : Indexed.Data V) (W S T U : Mask V) (p : ℕ) (I D : Mask V)

def charge :=
  FlowFee.charge d W S T U p I D +
    if (d.flowTables W S T U p I D).val.isSome then cost d else 0

theorem time_eq : (d.query W S T U p I D).time =
    (d.flowTables W S T U p I D).time +
      if (d.flowTables W S T U p I D).val.isSome then 2*d.vs.length+4 else 2 := by
  rw [Indexed.Data.query,Code.time_bind]
  cases (d.flowTables W S T U p I D).val <;>
    simp only [Code.time_bind,Code.time_pure,Indexed.Data.time_materialize,Option.isSome_none,
      Option.isSome_some,Bool.false_eq_true,if_true,if_false]
  omega

theorem charge_le_thirty :
    charge d W S T U p I D ≤ 30*(d.query W S T U p I D).time := by
  have := FlowFee.charge_le_thirty d W S T U p I D
  rw [charge,cost,time_eq]
  split <;> omega

theorem charge_le :
    charge d W S T U p I D ≤ 32*(d.query W S T U p I D).time :=
  (charge_le_thirty d W S T U p I D).trans (Nat.mul_le_mul_right _ (by decide))

end DFVS.Flat.FarSide
