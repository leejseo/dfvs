import RegionBanks
import RegionTest

/-!
# Choosing a division after four region tests

The selector reads four acyclicity bits and a budget. It returns a
side code and sets two registers for the child budget and the flag
controlling whether to retain the remainder.
-/
namespace DFVS.Flat.Regions
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words Keep GraphAt width)
open Indexed (Mask Division Code zero)

/-- Registers 0 through 2 are constants. The next four registers hold
the acyclicity bits for the left and right sides, then their remainders.
Register 7 holds the budget. Register 8 starts clear and records whether
the selected remainder is cyclic. -/
def program : Program .standard 9 := [
  .branch (.eq 3 0) 3, .branch (.eq 4 0) 7, .halt 0,
  .branch (.eq 5 1) 6, .op (.copy 8 1), .op (.bin .sub 7 7 1), .halt 1,
  .branch (.eq 6 1) 10, .op (.copy 8 1), .op (.bin .sub 7 7 1), .halt 2]

theorem fixed : program.length = 11 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

structure Choice where
  side : ℕ
  budget : ℕ
  keep : ℕ

def choose (k : ℕ) (l r u v : Bool) : Choice :=
  if l then
    if r then ⟨0,k,0⟩ else if v then ⟨2,k,0⟩ else ⟨2,k-1,1⟩
  else if u then ⟨1,k,0⟩ else ⟨1,k-1,1⟩

def regs (M : Mem) (l r u v : Bool) (k keep : ℕ) : Data 9 :=
  ⟨![0,1,2,l.toNat,r.toNat,u.toNat,v.toNat,k,keep],M⟩

def entry (M : Mem) (k : ℕ) (l r u v : Bool) : State 9 :=
  ⟨0,regs M l r u v k 0⟩

variable {M N : Mem} {q w k i t : ℕ} {l r u v : Bool} {X : Data 9} {dst : State 9}
private theorem skip (u v : Fin 9) (j : ℕ) (h : program[i]? = some (.branch (.eq u v) j))
    (hne : X.regs u ≠ X.regs v) (g : Runs w program ⟨i+1,X⟩ dst t) :
    Runs w program ⟨i,X⟩ dst (t+1) := by
  refine g.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨i,X⟩) h,if_neg (show ¬(Cond.eq u v).Holds X from hne)]

private theorem test (u v : Fin 9) (j : ℕ) (h : program[i]? = some (.branch (.eq u v) j))
    (heq : X.regs u = X.regs v) (g : Runs w program ⟨j,X⟩ dst t) :
    Runs w program ⟨i,X⟩ dst (t+1) := by
  refine g.head _ _ _ _ ?_
  unfold Next
  rw [step_branch (s := ⟨i,X⟩) h,if_pos (show (Cond.eq u v).Holds X from heq)]

private theorem shrink (hc : program[i]? = some (.op (.copy 8 1)))
    (hs : program[i+1]? = some (.op (.bin .sub 7 7 1))) (hw : Fits w k) :
    Runs w program ⟨i,regs M l r u v k 0⟩ ⟨i+2,regs M l r u v (k-1) 1⟩ 2 := by
  refine Relation.RelatesInSteps.head _ ⟨i+1,regs M l r u v k 1⟩ _ _ ?_ ?_
  · refine step_op (s := ⟨i,regs M l r u v k 0⟩) hc ?_
    rw [Op.eval_copy]
    apply congrArg some
    apply Data.ext
    · funext z; fin_cases z <;> rfl
    rfl
  apply Relation.RelatesInSteps.single
  refine step_op (s := ⟨i+1,regs M l r u v k 1⟩) hs ?_
  change (regs M l r u v k 1).put w 7 (k-1) = _
  rw [Data.put_of_fits (hw.of_le (Nat.sub_le _ _))]
  apply congrArg some
  apply Data.ext
  · funext z; fin_cases z <;> rfl
  rfl

structure Selected (w : ℕ) (M : Mem) (k : ℕ) (l r u v : Bool) : Prop where
  trace : let a := choose k l r u v
          ∃ pc t, t+1 ≤ 6 ∧
            Runs w program (entry M k l r u v) ⟨pc,regs M l r u v a.budget a.keep⟩ t ∧
            step w program ⟨pc,regs M l r u v a.budget a.keep⟩ = .halt a.side

theorem select (hw : Fits w k) (M : Mem) (l r u v : Bool) : Selected w M k l r u v := by
  constructor
  cases l with
  | false =>
    cases u with
    | false =>
      refine ⟨6,4,by decide,?_,step_halt (s := ⟨6,regs M false r false v (k-1) 1⟩) (i := 1) rfl⟩
      refine test 3 0 3 rfl rfl ?_
      refine skip 5 1 6 rfl (by decide : (0:ℕ) ≠ 1) ?_
      exact shrink (i := 4) rfl rfl hw
    | true =>
      refine ⟨6,2,by decide,?_,step_halt (s := ⟨6,regs M false r true v k 0⟩) (i := 1) rfl⟩
      refine test 3 0 3 rfl rfl ?_
      exact test 5 1 6 rfl rfl (.refl _)
  | true =>
    cases r with
    | true =>
      refine ⟨2,2,by decide,?_,step_halt (s := ⟨2,regs M true true u v k 0⟩) (i := 0) rfl⟩
      refine skip 3 0 3 rfl (by decide : (1:ℕ) ≠ 0) ?_
      exact skip 4 0 7 rfl (by decide : (1:ℕ) ≠ 0) (.refl _)
    | false =>
      cases v with
      | true =>
        refine ⟨10,3,by decide,?_,step_halt (s := ⟨10,regs M true false u true k 0⟩) (i := 2) rfl⟩
        refine skip 3 0 3 rfl (by decide : (1:ℕ) ≠ 0) ?_
        refine test 4 0 7 rfl rfl ?_
        exact test 6 1 10 rfl rfl (.refl _)
      | false =>
        refine ⟨10,5,by decide,?_,step_halt (s := ⟨10,regs M true false u false (k-1) 1⟩) (i := 2) rfl⟩
        refine skip 3 0 3 rfl (by decide : (1:ℕ) ≠ 0) ?_
        refine test 4 0 7 rfl rfl ?_
        refine skip 6 1 10 rfl (by decide : (0:ℕ) ≠ 1) ?_
        exact shrink (i := 8) rfl rfl hw

theorem Selected.halt (s : Selected w M k l r u v) :
    ∃ t ≤ 6, run w program 6 (entry M k l r u v) = some ((choose k l r u v).side,t) := by
  obtain ⟨_,t,ht,go,stop⟩ := s.trace
  exact ⟨t+1,ht,run_mono (Executes.of_runs go (Executes.halt stop)).run_eq ht⟩

theorem bounded {s : State 9} (hm : Words w M) (hk : Fits w k) (ht : Fits w 2)
    (go : Runs w program (entry M k l r u v) s t) : s.data.Bounded w := by
  apply go.bounded
  have bit (x : Bool) : Fits w x.toNat := ht.of_le (by cases x <;> decide)
  refine ⟨?_,hm⟩
  intro z
  fin_cases z
  · exact fits_zero _
  · exact ht.of_le (show 1 ≤ 2 by decide)
  · exact ht
  · exact bit l
  · exact bit r
  · exact bit u
  · exact bit v
  · exact hk
  exact fits_zero _

/-! ### The masks and the indexed decision -/

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {S B R Y : Mask V}

structure Masks (V : Type) where
  nextS : Mask V
  nextB : Mask V
  left : Mask V
  right : Mask V
  restL : Mask V
  restR : Mask V

def decode (z : Masks V) (a : Choice) : Option (Division V) × Mask V × Mask V :=
  let plan := if a.side = 0 then none else
    let main := if a.side = 1 then z.left else z.right
    let rest := if a.keep = 0 then zero else if a.side = 1 then z.restL else z.restR
    some (⟨z.nextS,main,rest,a.budget⟩ : Division V)
  (plan,z.nextS,z.nextB)

theorem decode_choose (z : Masks V) (k : ℕ) (l r u v : Bool) :
    let pl : Division V := if u then ⟨z.nextS,z.left,zero,k⟩ else ⟨z.nextS,z.left,z.restL,k-1⟩
    let pr : Division V := if v then ⟨z.nextS,z.right,zero,k⟩ else ⟨z.nextS,z.right,z.restR,k-1⟩
    decode z (choose k l r u v) =
      (if l then if r then none else some pr else some pl,z.nextS,z.nextB) := by
  cases l
  · cases u <;> rfl
  cases r
  · cases v <;> rfl
  rfl

variable [DecidableEq V]

open Indexed (cup capM diff) in
def masks (d : Indexed.Data V) (S B R Y : Mask V) : Masks V :=
  let K := cup (d.boundary R).val (d.boundary Y).val
  ⟨cup S K,diff (capM B (diff Y R)) K,diff (capM B R) K,diff (diff B Y) K,
    diff (diff B R) K,diff (capM B Y) K⟩

variable [Fintype V]

def choice (d : Indexed.Data V) (k : ℕ) (z : Masks V) :=
  choose k (d.acyclicRegion z.left).val (d.acyclicRegion z.right).val
    (d.acyclicRegion z.restL).val (d.acyclicRegion z.restR).val

theorem agreement (hd : d.Valid) (k : ℕ) (S B R Y : Mask V) :
    let z := masks d S B R Y
    decode z (choice d k z) = (d.regions k S B R Y).val := by
  dsimp only [choice]
  rw [decode_choose]
  simp only [Indexed.Data.regions,Code.val_bind,Code.val_pure,hd.materialize,
    Indexed.Data.finishRegion,masks]
  rfl

def prepareTime (d : Indexed.Data V) (R Y : Mask V) :=
  (d.boundary R).time+(d.boundary Y).time+7*(2*d.vs.length+1)+9

def testTime (d : Indexed.Data V) (z : Masks V) :=
  (d.acyclicRegion z.left).time+(d.acyclicRegion z.right).time+
    (d.acyclicRegion z.restL).time+(d.acyclicRegion z.restR).time

theorem time_eq (hd : d.Valid) (k : ℕ) (S B R Y : Mask V) :
    (d.regions k S B R Y).time =
      prepareTime d R Y+testTime d (masks d S B R Y)+9 := by
  simp only [Indexed.Data.regions,Code.time_bind,Code.val_bind,Code.time_pure,
    Indexed.Data.time_materialize,hd.materialize,Indexed.Data.finishRegion,
    prepareTime,testTime,masks]
  omega

/-- Separate allowances for the boundary and mask scans, four region
tests and the selector. The selector cost is independent of k. -/
def charge (d : Indexed.Data V) (_k : ℕ) (S B R Y : Mask V) :=
  32*prepareTime d R Y+30*testTime d (masks d S B R Y)+6

theorem charge_le (hd : d.Valid) (k : ℕ) (S B R Y : Mask V) :
    charge d k S B R Y ≤ 32*(d.regions k S B R Y).time := by
  rw [charge,time_eq hd]
  omega

/-! ### Link the four machine results to the selector -/

/-- Each input bit to the selector comes from the final halt of the
corresponding region test. -/
structure Tested (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) (A : Mask V)
    (x : Bool) : Prop where
  computed : RegionTest.Computed q M N key d A
  result : run (width q) RegionTest.program 2 (RegionTest.entry N (RegionTest.word key d A)) =
    some (x.toNat,2)

/-- The component bounds, including six instructions for the selector. -/
def components (d : Indexed.Data V) (z : Masks V) :=
  RegionBanks.charge d+RegionTest.charge d z.left+RegionTest.charge d z.right+
    RegionTest.charge d z.restL+RegionTest.charge d z.restR+6

structure Computed (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (k : ℕ) (S B R Y : Mask V) : Prop where
  words : Words (width q) N
  keep : Keep M N (Slots.stride q) (42*(q*q))
  graph : GraphAt N key d (8*q)
  trace :
    let z := masks d S B R Y
    ∃ H I J K l r u v, RegionBanks.Computed q M H key d S B R Y ∧
      Tested q H I key d z.left l ∧ Tested q I J key d z.right r ∧
      Tested q J K key d z.restL u ∧ Tested q K N key d z.restR v ∧
      (entry N k l r u v).data.Bounded (width q) ∧
      Selected (width q) N k l r u v ∧
      decode z (choose k l r u v) = (d.regions k S B R Y).val
  halt :
    let z := masks d S B R Y
    ∃ t ≤ 6, run (width q) program 6 (entry N k (d.acyclicRegion z.left).val
      (d.acyclicRegion z.right).val (d.acyclicRegion z.restL).val (d.acyclicRegion z.restR).val) =
      some ((choice d k z).side,t)
  time : components d (masks d S B R Y) ≤ charge d k S B R Y

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (S B R Y : Mask V) :
    ∃ N, Computed q M N key d k S B R Y := by
  let z := masks d S B R Y
  obtain ⟨H,a⟩ := RegionBanks.execute hd hn hv hm hg S B R Y
  obtain ⟨I,b⟩ := RegionTest.execute hd hn hv a.words a.graph z.left
  obtain ⟨J,c⟩ := RegionTest.execute hd hn hv b.words b.graph z.right
  obtain ⟨K,e⟩ := RegionTest.execute hd hn hv c.words c.graph z.restL
  obtain ⟨N,f⟩ := RegionTest.execute hd hn hv e.words e.graph z.restR
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw : Fits (width q) (14*q) :=
    (Slots.room hq (i:=0) (by omega)).of_le (Nat.le_add_right _ _)
  have hf : Fits (width q) k := hw.of_le (by omega)
  have sel := select hf N (d.acyclicRegion z.left).val (d.acyclicRegion z.right).val
    (d.acyclicRegion z.restL).val (d.acyclicRegion z.restR).val
  refine ⟨N,f.words,(((a.keep.trans b.keep).trans c.keep).trans e.keep).trans f.keep,
    f.graph,?_,sel.halt,?_⟩
  · exact ⟨H,I,J,K,_,_,_,_,a,⟨b,b.halt⟩,⟨c,c.halt⟩,⟨e,e.halt⟩,⟨f,f.halt⟩,
      bounded f.words hf (hw.of_le (by omega)) (.refl _),sel,agreement hd k S B R Y⟩
  · have ha : RegionBanks.charge d ≤ 32*prepareTime d R Y := a.time
    have hb := RegionTest.charge_le hd z.left
    have hc := RegionTest.charge_le hd z.right
    have he := RegionTest.charge_le hd z.restL
    have hf' := RegionTest.charge_le hd z.restR
    change components d z ≤ 32*prepareTime d R Y+30*testTime d z+6
    unfold components testTime
    omega

end DFVS.Flat.Regions
