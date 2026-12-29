import WalkISAFrame

/-! # Initial state, cut retirement and final proposal -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open Slots (width Words BankAt GraphAt stride)
open Indexed (State Mask cup diff)
open LinkGate (Addr low high)
open RegionStage (base)
open Induce (Mem)
open WalkState (Held move)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {M N : Mem} {q : ℕ}
    {W Z : Mask V} {x : State V}

def start := prime.seq (copy (low 14) (low 21))
def finish := copy (low 20) (low 0)
def retire :=
  (((gate .union (low 20) (low 0) (high 0)).seq
    (gate .diff (low 21) (low 22) (high 1))).seq
    (copy (high 0) (low 20))).seq (copy (high 1) (low 21))

def retireTime (d : Indexed.Data V) := gateTime d .union + gateTime d .diff + transfer d + transfer d

theorem start_good : start.Good := prime_good.seq (copy_good _ _)
theorem finish_good : finish.Good := copy_good _ _
theorem retire_good : retire.Good :=
  (((gate_good _ _ _ _).seq (gate_good _ _ _ _)).seq (copy_good _ _)).seq (copy_good _ _)

theorem start_run (hv : d.vol ≤ q) (hm : Words (width q) M)
    (e : WalkState.Started q M N key d W) : On start q d M N (primeTime d + transfer d) := by
  obtain ⟨P,c,t⟩ := e.trace
  refine (reset hv hm c).seq (WalkISA.move hv c.words (key:=key) (X:=W) (low 14) (low 21) ?_ ?_ (by simpa [low,Addr.atQ] using t))
  all_goals simp [low,Addr.atQ]; omega

theorem finish_run (hv : d.vol ≤ q) (hm : Words (width q) M)
    (e : WalkState.Moved q M N key d W (20*q) 0) : On finish q d M N (transfer d) := by
  refine WalkISA.move hv hm (key:=key) (X:=W) (low 20) (low 0) ?_ ?_ ?_
  · simp [low,Addr.atQ]; omega
  · simp [low,Addr.atQ]; omega
  · simpa [low,Addr.atQ] using e

variable [DecidableEq V]

theorem update (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (hx : Held q M key x)
    (hz : BankAt M key Z 0) {L : Mask V} (hl : BankAt M key L (22*q)) :
    ∃ N, WalkState.Updated q M N key d x L Z ∧ On retire q d M N (retireTime d) := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hqq : q ≤ q*q := Nat.le_mul_of_pos_left _ hq
  have := WalkState.big hq
  obtain ⟨B,b⟩ := WalkISA.apply (c := base q) (Z := cup x.1 Z)
    hd hn hv hm hg .union hx.deleted hz
    (by omega) (by omega) le_rfl (by omega) (Gates.diagonal (g := .union) hd _ _ (by decide))
  have active := b.carry hn hx.active (by omega)
  have block := b.carry hn hl (by omega)
  obtain ⟨C,c⟩ := WalkISA.apply (c := base q+q) (Z := diff x.2 L)
    hd hn hv b.words b.graph .diff active block
    (by omega) (by omega) (by omega) (by omega) (Gates.diagonal (g := .diff) hd _ _ (by decide))
  have out := c.carry hn b.output le_rfl
  obtain ⟨D,e⟩ := WalkState.move (b := 20*q) hd hn hv c.words c.graph out
    (.inr (by omega)) (.inl (by omega)) (by omega) (by omega)
  have dif := c.output.frame hn.lt (e.frame.keep (.inr (by omega)))
  obtain ⟨N,f⟩ := WalkState.move (b := 21*q) hd hn hv e.words e.graph dif
    (.inr (by omega)) (.inl (by omega)) (by omega) (by omega)
  have kept := (b.keep.trans c.keep).sub (s := stride q) (t := 20*q)
    le_rfl (by omega)
  refine ⟨N,⟨f.words,f.graph,?_,(kept.trans (e.frame.keep (.inl le_rfl))).trans
    (f.frame.keep (.inl (by omega))),
    ((b.keep.trans c.keep).sub (by unfold stride; omega) le_rfl).trans
      ((e.frame.keep (.inr (by omega))).trans (f.frame.keep (.inr (by omega)))),B,C,D,b.toStage,c.toStage,e,f⟩,?_⟩
  · rw [WalkState.next,hd.materialize,hd.materialize]
    exact ⟨e.result.frame hn.lt (f.frame.keep (.inl (by omega))),f.result⟩


  · unfold base at *
    have gb := mask hv hm (g:=.union) (X:=x.1) (Y:=Z) (Z:=cup x.1 Z) (M:=M) (N:=B)
      (key:=key) (low 20) (low 0) (high 0) (by simp [low,high,Addr.atQ]; omega)
      (by simp [low,high,Addr.atQ]; omega) (by simp [high,Addr.atQ]; omega)
      (by simp [high,Addr.atQ,base]; omega) (by simpa [low,high,Addr.atQ] using b)
    have gc := mask hv b.words (g:=.diff) (X:=x.2) (Y:=L) (Z:=diff x.2 L) (M:=B) (N:=C)
      (key:=key) (low 21) (low 22) (high 1) (by simp [low,high,Addr.atQ]; omega)
      (by simp [low,high,Addr.atQ]; omega) (by simp [high,Addr.atQ]; omega)
      (by simp [high,Addr.atQ,base]; omega) (by simpa [low,high,Addr.atQ] using c)
    refine ((gb.seq gc).seq (WalkISA.move hv c.words (key:=key) (N:=D) (X:=cup x.1 Z)
      (high 0) (low 20) ?_ ?_ ?_)).seq
      (WalkISA.move hv e.words (key:=key) (X:=diff x.2 L) (high 1) (low 21) ?_ ?_ ?_)
    all_goals first | simpa [low,high,Addr.atQ] using e | simpa [low,high,Addr.atQ] using f |
      simp [low,high,Addr.atQ]; omega

end DFVS.Flat.WalkISA
