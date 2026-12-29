import Slots
import DFVS.RamMedianBounds

/-!
# Writing the two sides at a histogram crossing

The time bank is read-only. Each diagonal record supplies a key, so the
program touches two output cells for each vertex of the current graph.
A missing crossing is encoded by n+1. Both endpoint cases then use the
same strict and weak comparisons as an interior crossing.
-/
namespace DFVS.Flat.MedianPair
open Cslib.WordRAM
open Induce (Mem)
open Slots (BankAt GraphAt Words WritesIn)

variable {V : Type} {d : Indexed.Data V} {key a : V → ℕ}
  {w q n g i e h x y z u t : ℕ} {M N : Mem}

/-- The crossing word alone determines both masks. -/
theorem pair_eq (ht : ∀ v, a v ≤ n+1) (o : Option ℕ) :
    RamMedian.pair n a o =
      ((fun v => decide (a v < o.getD (n+1))),(fun v => decide (a v ≤ o.getD (n+1)))) := by
  rcases o with _ | (_ | j) <;> apply Prod.ext <;> funext v <;>
    simp [RamMedian.pair,RamMedian.side,Indexed.zero,Indexed.one,ht]

/-- Registers 3 and 4 are the read cursor and limit. Registers 5, 6 and
7 hold the time base, the second mask base and the threshold. The last
three hold the key, the time and the address in the second mask. -/
def program : Program .standard 11 := [
  .branch (.eq 3 4) 17, .op (.load 8 3), .op (.bin .add 9 8 5),
  .op (.load 9 9), .op (.bin .add 10 8 6),
  .branch (.lt 9 7) 8, .op (.store 8 0), .jump 10, .op (.store 8 1), .jump 10,
  .branch (.lt 7 9) 13, .op (.store 10 1), .jump 15, .op (.store 10 0), .jump 15,
  .op (.bin .add 3 3 2), .jump 0, .halt 0]

theorem fixed : program.length = 18 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def regs (M : Mem) (i e g q h x y z : ℕ) : Data 11 :=
  ⟨![0,1,2,i,e,g,q,h,x,y,z],M⟩

def entry (M : Mem) (q g h : ℕ) (d : Indexed.Data V) : State 11 :=
  ⟨0,regs M (8*q) (8*q+2*d.vs.length) g q h 0 0 0⟩

def cost (d : Indexed.Data V) := 13*d.vs.length+2

theorem cost_le (d : Indexed.Data V) : cost d ≤ 24*d.vol := by
  unfold cost Indexed.Data.vol
  omega

private theorem fetch (hi : i+2 ≤ e) (hk : M i = u) (ha : M (u+g) = t)
    (wg : Fits w (u+g)) (wq : Fits w (u+q)) :
    Runs w program ⟨0,regs M i e g q h x y z⟩ ⟨5,regs M i e g q h u t (u+q)⟩ 5 := by
  refine Relation.RelatesInSteps.head _ ⟨1,regs M i e g q h x y z⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .eq 3 4) (t := 17) rfl,if_neg (by change i ≠ e; omega)]
  refine Relation.RelatesInSteps.head _ ⟨2,regs M i e g q h u y z⟩ _ _ ?_ ?_
  · refine step_op (s := ⟨1,regs M i e g q h x y z⟩) (o := .load 8 3) rfl ?_
    change some ((regs M i e g q h x y z).set 8 (M i)) = _
    rw [hk]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  refine Relation.RelatesInSteps.head _ ⟨3,regs M i e g q h u (u+g) z⟩ _ _ ?_ ?_
  · refine step_op (s := ⟨2,regs M i e g q h u y z⟩) (o := .bin .add 9 8 5) rfl ?_
    change (regs M i e g q h u y z).put w 9 (u+g) = _
    rw [Data.put_of_fits wg]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  refine Relation.RelatesInSteps.head _ ⟨4,regs M i e g q h u t z⟩ _ _ ?_ ?_
  · refine step_op (s := ⟨3,regs M i e g q h u (u+g) z⟩) (o := .load 9 9) rfl ?_
    change some ((regs M i e g q h u (u+g) z).set 9 (M (u+g))) = _
    rw [ha]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  refine .single (step_op (s := ⟨4,regs M i e g q h u t z⟩) (o := .bin .add 10 8 6) rfl ?_)
  change (regs M i e g q h u t z).put w 10 (u+q) = _
  rw [Data.put_of_fits wq]
  apply congrArg some
  refine Data.ext ?_ rfl
  funext r; fin_cases r <;> rfl

private theorem strict :
    Runs w program ⟨5,regs M i e g q h u t z⟩
      ⟨10,regs (Function.update M u (decide (t < h)).toNat) i e g q h u t z⟩ 3 := by
  let b := regs M i e g q h u t z
  by_cases lt : t < h
  · rw [decide_eq_true lt]
    let c := regs (Function.update M u 1) i e g q h u t z
    refine Relation.RelatesInSteps.head _ ⟨8,b⟩ _ _ ?_ ?_
    · unfold Next
      rw [step_branch (c := .lt 9 7) (t := 8) rfl,if_pos (by exact lt)]
    refine .head _ ⟨9,c⟩ _ _ ?_ ?_
    · exact step_op (s := ⟨8,b⟩) (o := .store 8 1) rfl rfl
    exact .single (step_jump (s := ⟨9,c⟩) (t := 10) rfl)
  rw [decide_eq_false lt]
  let c := regs (Function.update M u 0) i e g q h u t z
  refine Relation.RelatesInSteps.head _ ⟨6,b⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .lt 9 7) (t := 8) rfl,if_neg (by exact lt)]
  refine .head _ ⟨7,c⟩ _ _ ?_ ?_
  · exact step_op (s := ⟨6,b⟩) (o := .store 8 0) rfl rfl
  exact .single (step_jump (s := ⟨7,c⟩) (t := 10) rfl)

private theorem weak :
    Runs w program ⟨10,regs M i e g q h u t z⟩
      ⟨15,regs (Function.update M z (decide (t ≤ h)).toNat) i e g q h u t z⟩ 3 := by
  let b := regs M i e g q h u t z
  by_cases lt : h < t
  · rw [decide_eq_false (Nat.not_le.mpr lt)]
    let c := regs (Function.update M z 0) i e g q h u t z
    refine Relation.RelatesInSteps.head _ ⟨13,b⟩ _ _ ?_ ?_
    · unfold Next
      rw [step_branch (c := .lt 7 9) (t := 13) rfl,if_pos (by exact lt)]
    refine .head _ ⟨14,c⟩ _ _ ?_ ?_
    · exact step_op (s := ⟨13,b⟩) (o := .store 10 0) rfl rfl
    exact .single (step_jump (s := ⟨14,c⟩) (t := 15) rfl)
  rw [decide_eq_true (Nat.le_of_not_lt lt)]
  let c := regs (Function.update M z 1) i e g q h u t z
  refine Relation.RelatesInSteps.head _ ⟨11,b⟩ _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .lt 7 9) (t := 13) rfl,if_neg (by exact lt)]
  refine .head _ ⟨12,c⟩ _ _ ?_ ?_
  · exact step_op (s := ⟨11,b⟩) (o := .store 10 1) rfl rfl
  exact .single (step_jump (s := ⟨12,c⟩) (t := 15) rfl)

private theorem advance (wf : Fits w (i+2)) :
    Runs w program ⟨15,regs M i e g q h u t z⟩
      ⟨0,regs M (i+2) e g q h u t z⟩ 2 := by
  refine Relation.RelatesInSteps.head _ ⟨16,regs M (i+2) e g q h u t z⟩ _ _ ?_ ?_
  · refine step_op (s := ⟨15,regs M i e g q h u t z⟩) (o := .bin .add 3 3 2) rfl ?_
    change (regs M i e g q h u t z).put w 3 (i+2) = _
    rw [Data.put_of_fits wf]
    apply congrArg some
    refine Data.ext ?_ rfl
    funext r; fin_cases r <;> rfl
  exact .single (step_jump (s := ⟨16,regs M (i+2) e g q h u t z⟩) (t := 0) rfl)

private def put (M : Mem) (q u t h : ℕ) :=
  Function.update (Function.update M u (decide (t < h)).toNat)
    (u+q) (decide (t ≤ h)).toNat

private theorem away (h₁ : z ≠ u) (h₂ : z ≠ u+q) : put M q u t h z = M z := by
  rw [put,Function.update_of_ne h₂,Function.update_of_ne h₁]

private theorem iteration (hi : i+2 ≤ e) (hk : M i = u) (ha : M (u+g) = t)
    (wg : Fits w (u+g)) (wq : Fits w (u+q)) (we : Fits w e) :
    Runs w program ⟨0,regs M i e g q h x y z⟩
      ⟨0,regs (put M q u t h) (i+2) e g q h u t (u+q)⟩ 13 :=
  (((fetch hi hk ha wg wq).trans strict).trans weak).trans (advance (we.of_le hi))

/-- For the unread suffix the only locations changed are its two
mask cells per key. In particular every remaining event time survives. -/
private theorem scan (L : List V) (hn : Keys.Names key q) (he : i+2*L.length = e)
    (hi : 8*q ≤ i) (lo : 2*q ≤ g) (hg : g+q ≤ 8*q) (we : Fits w e)
    (hr : Block.HoldsList i (Induce.words key (Induce.diag L)) M)
    (ha : ∀ v, M (key v+g) = a v) :
    ∃ N x' y' z',
      Runs w program ⟨0,regs M i e g q h x y z⟩ ⟨17,regs N e e g q h x' y' z'⟩ (13*L.length+1) ∧
      (∀ v ∈ L, N (key v) = (decide (a v < h)).toNat ∧
        N (key v+q) = (decide (a v ≤ h)).toNat) ∧
      (∀ j, (∀ v ∈ L, j ≠ key v ∧ j ≠ key v+q) → N j = M j) := by
  induction L generalizing i M x y z with
  | nil =>
    have : i = e := by simpa using he
    subst i
    refine ⟨M,x,y,z,.single ?_,by simp,fun j _ => rfl⟩
    unfold Next
    rw [step_branch (c := .eq 3 4) (t := 17) rfl,if_pos (by rfl)]
  | cons v L ih =>
    rw [List.length_cons] at he
    obtain ⟨hk,_,hr⟩ :=
      (Block.holdsList_cons_iff.mp hr).imp_right Block.holdsList_cons_iff.mp
    have hv := hn.lt v
    let P := put M q (key v) (a v) h
    have hold : Block.HoldsList (i+2) (Induce.words key (Induce.diag L)) P :=
      hr.frame fun j l _ => away (by omega) (by omega)
    have times : ∀ u, P (key u+g) = a u :=
      fun u => (away (M := M) (q := q) (u := key v) (z := key u+g)
        (by omega) (by omega)).trans (ha u)
    obtain ⟨N,x',y',z',go,hit,fr⟩ := ih (x := key v) (y := a v) (z := key v+q)
      (by omega) (by omega) hold times
    refine ⟨N,x',y',z',?_,?_,?_⟩
    · have step := iteration (h := h) (q := q) (x := x) (y := y) (z := z)
        (by omega) hk (ha v) (we.of_le (by omega)) (we.of_le (by omega)) we
      rw [List.length_cons,show 13*(L.length+1)+1 = 13+(13*L.length+1) by omega]
      exact step.trans go
    · intro u hu
      by_cases htail : u ∈ L
      · exact hit u htail
      have hu' := (List.mem_cons.mp hu).resolve_right htail
      subst u
      have diff (u : V) (hu : u ∈ L) : key v ≠ key u :=
        fun eq => htail ((hn.inj eq).symm ▸ hu)
      rw [fr _ (fun u hu => ⟨diff u hu,by omega⟩),
        fr _ (fun u hu => by have := hn.lt u; have := diff u hu; omega)]
      unfold P put
      rw [Function.update_of_ne (show key v ≠ key v+q by omega),
        Function.update_self,Function.update_self]
      exact ⟨rfl,rfl⟩
    intro j outside
    rw [fr _ (fun u hu => outside u (.tail _ hu))]
    exact away (outside v (.head _)).1 (outside v (.head _)).2

/-- Besides the output values, keep the exact final cursor, a bound
for all register states, and the input graph and event bank. -/
structure Written (w q n g : ℕ) (M N : Mem) (key : V → ℕ)
    (d : Indexed.Data V) (a : V → ℕ) (o : Option ℕ) : Prop where
  words : Words w N
  frame : WritesIn M N 0 (2*q)
  left : BankAt N key (RamMedian.pair n a o).1 0
  right : BankAt N key (RamMedian.pair n a o).2 q
  times : ∀ v, N (key v+g) = a v
  graph : GraphAt N key d (8*q)
  untouched : ∀ j, (∀ v, j ≠ key v ∧ j ≠ key v+q) → N j = M j
  initial : (entry M q g (o.getD (n+1)) d).data.Bounded w
  trace :
    let e := 8*q+2*d.vs.length
    let h := o.getD (n+1)
    ∃ x y z, Runs w program (entry M q g h d)
      ⟨17,regs N e e g q h x y z⟩ (13*d.vs.length+1)
  halt : run w program (cost d) (entry M q g (o.getD (n+1)) d) = some (0,cost d)
  le : cost d ≤ 24*d.vol

theorem bounded {s : State 11} (hv : d.vol ≤ q) (hm : Words w M)
    (hi : g+q ≤ 8*q) (hw : Fits w (14*q)) (hf : Fits w h)
    (go : Runs w program (entry M q g h d) s t) : s.data.Bounded w := by
  apply go.bounded
  unfold Indexed.Data.vol at hv
  refine ⟨?_,hm⟩
  intro r
  fin_cases r <;> first | exact hf | (apply hw.of_le; simp [entry,regs] <;> omega)

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words w M) (hg : GraphAt M key d (8*q)) (ha : ∀ v, M (key v+g) = a v)
    (lo : 2*q ≤ g) (hi : g+q ≤ 8*q) (hw : Fits w (14*q)) (he : Fits w (n+1))
    (ht : ∀ v, a v ≤ n+1) (o : Option ℕ) (ho : o.getD (n+1) ≤ n+1) :
    ∃ N, Written w q n g M N key d a o := by
  let e := 8*q+2*d.vs.length
  let h := o.getD (n+1)
  have we : Fits w e := hw.of_le (by unfold e; unfold Indexed.Data.vol at hv; omega)
  obtain ⟨N,x,y,z,go,hit,fr⟩ := scan (h := h) (x := 0) (y := 0) (z := 0)
    d.vs hn rfl le_rfl lo hi we hg.diagonal ha
  have init : (entry M q g h d).data.Bounded w :=
    bounded hv hm hi hw (he.of_le ho) (.refl _)
  have hh : step w program ⟨17,regs N e e g q h x y z⟩ = .halt 0 :=
    step_halt (s := ⟨17,regs N e e g q h x y z⟩) (i := 0) rfl
  have frame : WritesIn M N 0 (2*q) :=
    fun j hj => fr j (fun v _ => by have := hn.lt v; omega)
  refine ⟨N,(go.bounded init).2,frame,?_,?_,?_,?_,fun j hj => fr j (fun v _ => hj v),init,
    ⟨x,y,z,go⟩,(Executes.of_runs go (Executes.halt hh)).run_eq,cost_le d⟩
  · rw [pair_eq ht]
    exact fun v => (hit v (hd.verts.all v)).1
  · rw [pair_eq ht]
    exact fun v => (hit v (hd.verts.all v)).2
  · exact fun v => (frame _ (.inr (by omega))).trans (ha v)
  exact Block.HoldsList.frame hg fun _ l _ => frame _ (.inr (by omega))

end DFVS.Flat.MedianPair
