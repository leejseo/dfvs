import DFVS.RamRecTrace

/-!
# Running the first-order recursion to its first halt

The remaining tree length is a termination proof. The dispatcher tests
only the current machine tag and increments a control counter. Neither
the tree nor a precomputed time bound is an input to this dispatch.
-/

namespace DFVS.Indexed.RecControl
open Function
variable {R V : Type}

/-- Number of transitions after a return to this stack. A pending right
subtree has yet to run. -/
def Stack.remaining : {V : Type} → Stack R V → ℕ
  | _, .base => 1
  | _, .left _ b s => (tree b).events.length + s.remaining + 2
  | _, .right _ _ s => s.remaining + 1

def Machine.remaining : Machine R → ℕ
  | .enter t s => (tree t).events.length + s.remaining
  | .ret _ s => s.remaining
  | .done _ => 0

theorem remaining_start (t : Task R) : (start t).remaining = steps t := steps_eq t |>.symm

theorem remaining_enter (t : Task V) (s : Stack R V) :
    (tick (.enter t s)).remaining + 1 = (Machine.enter t s).remaining := by
  rw [tick]
  conv => rhs; rw [Machine.remaining,tree]
  cases he : branch t with
  | leaf => simp [Machine.remaining,Tree.events,Nat.add_comm]
  | fork p a b =>
    simp only [Machine.remaining,Stack.remaining,Tree.events,List.length_cons,
      List.length_append,List.length_nil]
    omega

theorem remaining_ret (x : Answer V) (s : Stack R V) :
    (tick (.ret x s)).remaining + 1 = (Machine.ret x s).remaining := by
  cases s <;> simp only [tick,resume,Machine.remaining,Stack.remaining]
  omega

/-- Run the recursive controller. Each iteration carries the next state
and the elapsed number of control transitions. -/
def drive (m : Machine R) (i : ℕ) : Answer R × ℕ :=
  match m with
  | .done x => (x,i)
  | .enter t s => drive (tick (.enter t s)) (i+1)
  | .ret x s => drive (tick (.ret x s)) (i+1)
termination_by m.remaining
decreasing_by
  · exact Nat.lt_of_succ_le (remaining_enter _ _).le
  · exact Nat.lt_of_succ_le (remaining_ret _ _).le

theorem drive_iterate (m : Machine R) (i j : ℕ) (hj : j ≤ m.remaining) :
    drive m i = drive (tick^[j] m) (i+j) := by
  induction j generalizing m i with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply,show i+(j+1) = (i+1)+j by omega]
    cases m with
    | done x => exact (Nat.not_succ_le_zero _ hj).elim
    | enter t s =>
      rw [drive]
      exact ih _ _ (Nat.le_of_succ_le_succ (hj.trans_eq (remaining_enter t s).symm))
    | ret x s =>
      rw [drive]
      exact ih _ _ (Nat.le_of_succ_le_succ (hj.trans_eq (remaining_ret x s).symm))

theorem drive_eq (t : Task R) :
    drive (start t) 0 = (t.search.val,steps t) := by
  rw [drive_iterate _ _ _ (remaining_start t).symm.le,(first t).1,drive,Nat.zero_add]

/-- At most three indexed overhead units are assigned to any event. -/
theorem control_le (m : Machine R) : control m ≤ 3 := by
  cases m with
  | done => exact Nat.zero_le _
  | ret x s => cases s <;> simp [control]
  | enter t s =>
    simp only [control,Task.overhead]
    split
    · decide
    split
    · decide
    split <;> decide

theorem control_bill (m : Machine R) (i : ℕ) : bill control i m ≤ 3*i := by
  induction i generalizing m with
  | zero => simp [bill]
  | succ i ih =>
    rw [bill]
    have := control_le m
    have := ih (tick m)
    omega

end DFVS.Indexed.RecControl
