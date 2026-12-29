import LinkPlace

/-! # Writing the selected division and returning its child budget -/
namespace DFVS.Flat.LinkExit
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (BankAt width Keep)
open Pivot (base)
open LinkBanks (StateAt Loc)
open LinkPlace (send Source)
open Indexed (Mask zero Division)
open LinkIf (branch)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {A B S R Y : Mask V}
  {q k j n m : ℕ} {x y z : Data 48} {p : Division V}

structure Result (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k : ℕ) (p : Division V) : Prop where
  out : ∃ j, StateAt z d key q k j
  sep : BankAt z.mem key p.S (2*q)
  left : BankAt z.mem key p.A 0
  right : BankAt z.mem key p.B q
  keep : Keep y.mem z.mem (12*q) (base q)
  high : ∀ i, base q+180*q ≤ i → z.mem i = y.mem i
  budget : z.regs 40 = p.budget
  done : z.regs 42 = 0

theorem set0 (s : StateAt y d key q k j) (v : ℕ) :
    StateAt (y.set 0 v) d key q k j :=
  ⟨LinkForward.same s.toLoc (LinkTables.keep _ (by decide)),s.words,s.graph⟩

theorem Result.set0 (h : Result y z d key q k p) (v : ℕ) : Result y (z.set 0 v) d key q k p :=
  ⟨h.out.imp (fun _ s => LinkExit.set0 s v),h.sep,h.left,h.right,h.keep,h.high,h.budget,h.done⟩

theorem Result.before (h : Result y z d key q k p)
    (lo : Keep x.mem y.mem (12*q) (base q))
    (hi : ∀ i, base q+180*q ≤ i → y.mem i = x.mem i) : Result x z d key q k p :=
  ⟨h.out,h.sep,h.left,h.right,lo.trans h.keep,fun i u => (h.high i u).trans (hi i u),h.budget,h.done⟩

def takeArgs : List (Arg 48) := [.copy 40 7,.const 42 0]
def smallArgs : List (Arg 48) := [.const 0 1,.bin .sub 40 26 0,.const 42 0]

def choose (m n : ℕ) :=
  (Segment.assignments takeArgs).seq (branch 8 0 (send m 0) (send m n))

def select := branch 25 1 (choose 18 20) (choose 19 21)

def exhausted := (send 22 0).seq (Segment.assignments smallArgs)

def failed := (((LinkBanks.copy 6 0).seq (LinkBanks.copy 7 2)).seq
  (LinkPlace.put 0 1)).seq (Segment.assignments smallArgs)

theorem choose_good (m n : ℕ) : (choose m n).Good :=
  (Segment.assignments_good _).seq (LinkIf.good _ _ (LinkPlace.good _ _) (LinkPlace.good _ _))

theorem good : select.Good := LinkIf.good _ _ (choose_good _ _) (choose_good _ _)

theorem exhausted_good : exhausted.Good :=
  (LinkPlace.good _ _).seq (Segment.assignments_good _)

theorem failed_good : failed.Good :=
  (((LinkBanks.copy_good _ _).seq (LinkBanks.copy_good _ _)).seq
    (LinkPlace.put_good _ _)).seq (Segment.assignments_good _)

theorem smaller (s : StateAt y d key q k j) (hq : 0 < q) (hk : k ≤ q)
    (hs : BankAt y.mem key S (2*q)) (hb : BankAt y.mem key B 0)
    (hz : BankAt y.mem key zero q) :
    ∃ z, (Segment.assignments smallArgs).RunsTo (width q) y z 3 ∧
      Result y z d key q k (Indexed.Data.smaller k S B) := by
  have hw := Pivot.room hq
  have ok : Arg.Safe (width q) y smallArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,smallArgs,Function.update,s.budget]
    exact ⟨hw.of_le (by omega),hw.of_le (by omega)⟩
  let u := Arg.eval y smallArgs
  have out : Loc u d q k j :=
    ⟨s.budget,s.volume,s.diag,s.size,s.endpos,s.arcpos,s.exponent,s.ctrl,s.base,s.wire,s.rounds⟩
  refine ⟨u,Segment.assign ok,⟨j,out,s.words,s.graph⟩,hs,hb,hz,fun _ _ _ => rfl,fun _ _ => rfl,?_,rfl⟩
  simp [u,Arg.eval,Arg.assign,Arg.value,Arg.dest,smallArgs,Function.update,s.budget,Indexed.Data.smaller]

theorem failure (s : StateAt y d key q k j)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (hb : BankAt y.mem key B (6*q)) (hs : BankAt y.mem key S (7*q)) :
    ∃ z t, failed.RunsTo (width q) y z t ∧ t ≤ 66*d.vs.length+78 ∧
      Result y z d key q k (Indexed.Data.smaller k S B) := by
  obtain ⟨a,g₁,c₁⟩ := LinkBanks.scatter s hd hn hv (by decide : 6 < 8) (by decide : 0 < 8)
    (by decide) hb
  obtain ⟨b,g₂,c₂⟩ := LinkBanks.scatter c₁.out hd hn hv (by decide : 7 < 8) (by decide : 2 < 8)
    (by decide) (c₁.keep hn (by decide : 7 ≠ 0) hs)
  obtain ⟨u,t,g₃,le,c₃⟩ := LinkPlace.store c₂.out hd hn hv (by decide : 0 ≤ 22)
    (by decide : 1 ≤ 1) (A := zero) (by rfl)
  have qpos := lt_of_lt_of_le (Nat.succ_pos _) hv
  have sep := c₂.val.frame hn.lt (N := u.mem) (fun i l r => c₃.keep i (by omega) (.inr (by omega)))
  have left := c₂.keep hn (by decide : 0 ≠ 2) c₁.val
  rw [zero_mul] at left
  have left' := left.frame hn.lt (N := u.mem) (fun i l r => c₃.keep i (by omega) (.inl (by omega)))
  have zero := c₃.result
  rw [one_mul] at zero
  obtain ⟨z,g₄,h⟩ := smaller c₃.out qpos hk sep left' zero
  refine ⟨z,_,((g₁.seq g₂).seq g₃).seq g₄,?_,h.before ?_ ?_⟩
  · unfold LinkBanks.copyTime; omega
  · intro i l r
    exact (c₃.keep i (by omega) (.inr (by omega))).trans
      ((c₂.high (by decide) i (by omega)).trans (c₁.high (by decide) i (by omega)))
  · intro i r
    exact (c₃.high i (by omega)).trans
      ((c₂.high (by decide) i (by omega)).trans (c₁.high (by decide) i (by omega)))

theorem exhaust (s : StateAt y d key q k j)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q)
    (hs : BankAt y.mem key S (base q+16*q)) (hb : BankAt y.mem key B (base q+22*q)) :
    ∃ z t, exhausted.RunsTo (width q) y z t ∧ t ≤ 78*d.vs.length+103 ∧
      Result y z d key q k (Indexed.Data.smaller k S B) := by
  obtain ⟨u,t,go,le,h⟩ := LinkPlace.execute s hd hn hv (by decide : 22 ≤ 22)
    (by decide : 0 ≤ 22) hs (A := B) (B := zero) hb (by rfl)
  obtain ⟨z,run,r⟩ := smaller h.out (lt_of_lt_of_le (Nat.succ_pos _) hv) hk h.sep h.left h.right
  exact ⟨z,_,go.seq run,by omega,r.before (h.keep.sub (by omega) (by omega))
    (fun i g => h.high i (by omega))⟩

end DFVS.Flat.LinkExit
