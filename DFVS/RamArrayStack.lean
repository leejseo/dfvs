import DFVS.RamStack

/-!
# Returning through a Lean array

The array contains exactly the live continuation frames, in order from
the outermost to the innermost call. Its size is the stack pointer.
All typing and range evidence is erased. In particular the dispatcher
reads the last entry of a nonempty array by index.

The counts below are for logical array operations and live entries.
They make no assumption about allocation, spare capacity, or copying
in a particular runtime representation of Lean arrays.
-/

namespace DFVS.Indexed.ArrayStack
open Function Code
variable {w : ℕ} {α β γ : Type}

/-- Stack representation used only in the proof of the simulation. -/
def encode : {β : Type} → Stack α β → Array Control.Frame
  | _, .nil => #[]
  | _, .push k s => (encode s).push (Control.frame k)

def Typed (a : Array Control.Frame) (α β : Type) : Prop :=
  ∃ s : Stack α β, a = encode s

variable {a : Array Control.Frame}

theorem Typed.base (h : Typed a α β) (e : a.size = 0) : β = α := by
  obtain ⟨s,rfl⟩ := h
  cases s with
  | nil => rfl
  | push => simp [encode] at e

theorem Typed.save (h : Typed a α β) (k : γ → Code β) :
    Typed (a.push (Control.frame k)) α γ := by
  obtain ⟨s,rfl⟩ := h
  exact ⟨.push k s,rfl⟩

def top (a : Array Control.Frame) (e : a.size ≠ 0) : Control.Frame :=
  a[a.size-1]'(by omega)

@[simp] theorem top_push (r : Control.Frame) (e : (a.push r).size ≠ 0) :
    top (a.push r) e = r := by simp [top]

theorem Typed.prev (h : Typed a α β) (e : a.size ≠ 0) :
    β = (top a e).arg ∧ Typed a.pop α (top a e).out := by
  obtain ⟨s,rfl⟩ := h
  cases s with
  | nil => exact (e rfl).elim
  | push k s =>
    simp only [encode,top_push,Array.pop_push]
    exact ⟨rfl,s,rfl⟩

inductive Machine (w : ℕ) (α : Type) where
  | run {β : Type} (pc : Code β) (cells : Array Control.Frame)
      (fits : cells.size < 2^w) (ok : Typed cells α β)
  | done (x : α)
  | overflow

def start (w : ℕ) (p : Code α) : Machine w α :=
  .run p #[] (Nat.two_pow_pos w) ⟨.nil,rfl⟩

/-- No separate pointer is maintained. -/
def sp : Machine w α → Control.Word w
  | .run _ a h _ => ⟨a.size,h⟩
  | _ => ⟨0,Nat.two_pow_pos _⟩

def resumeAt (a : Array Control.Frame) (fits : a.size < 2^w) (r : Control.Frame)
    (x : β) (ok : β = r.arg ∧ Typed a α r.out) : Machine w α :=
  .run (r.jump (cast ok.1 x)) a fits ok.2

/-- Check the all-ones sentinel before a push and check for an empty
array before a return. Neither test uses the modulus as an operand. -/
def tickAt (high : Control.Last w) : Machine w α → Machine w α
  | .done x => .done x
  | .overflow => .overflow
  | .run (.step f) a fits ok => .run (f ()) a fits ok
  | .run (.call p k) a _ ok =>
    if h : a.size < high.val.val then
      .run p (a.push (Control.frame k))
        (by rw [Array.size_push]; have := high.property; omega) (ok.save k)
    else .overflow
  | .run (.ret x) a fits ok =>
    if e : a.size = 0 then .done (cast (ok.base e) x)
    else
      let r := top a e
      resumeAt a.pop (by rw [Array.size_pop]; omega) r x (ok.prev e)

def live : Config α → ℕ
  | .run _ s => (encode s).size
  | .done _ => 0

inductive Matches : Machine w α → Config α → Prop
  | run {β : Type} (p : Code β) (s : Stack α β) (h : (encode s).size < 2^w) :
      Matches (.run p (encode s) h ⟨s,rfl⟩) (.run p s)
  | done (x : α) : Matches (.done x) (.done x)

theorem Matches.pointer {z : Machine w α} {q : Config α} (h : Matches z q) :
    (sp z).val = live q := by cases h <;> rfl

theorem Matches.advance (high : Control.Last w) {z : Machine w α} {q : Config α}
    (h : Matches z q) (room : live (Code.next q) < 2^w) :
    Matches (tickAt high z) (Code.next q) := by
  cases h with
  | done x => exact .done x
  | run p s fits =>
    cases p with
    | step f => exact .run _ _ fits
    | call p k =>
      have hlt : (encode s).size < high.val.val := by
        simp only [Code.next,live,encode,Array.size_push] at room
        have := high.property
        omega
      simp only [tickAt,dif_pos hlt,Code.next]
      exact .run p (.push k s) room
    | ret x =>
      cases s with
      | nil => exact .done x
      | push k s =>
        simp only [tickAt,encode,Array.size_push,Nat.succ_ne_zero,dif_neg not_false,
          top_push,Array.pop_push,Code.next]
        exact .run (k x) s room

/-- Extra live cells needed along the chosen branch. The continuation
runs after popping the frame saved for the subcall. -/
def depth : {α : Type} → Code α → ℕ
  | _, .ret _ => 0
  | _, .step f => depth (f ())
  | _, .call p k => max (depth p + 1) (depth (k p.val))

theorem depth_lt_time (p : Code α) : depth p < p.time := by
  induction p with
  | ret => exact Nat.zero_lt_one
  | step f ih =>
    rw [depth,time_step]
    exact (ih ()).trans (Nat.lt_succ_self _)
  | call p k ih hk =>
    change max (depth p + 1) (depth (k p.val)) < p.time + (k p.val).time + 1
    have := hk p.val
    omega

/-- Measure the active prefixes of one invocation, stopping just before
it returns to the surrounding stack. The maximum is attained. -/
theorem live_exact (p : Code β) (s : Stack α β) :
    (∀ i < p.time, live (Code.next^[i] (.run p s)) ≤ (encode s).size + depth p) ∧
    (∃ i < p.time, live (Code.next^[i] (.run p s)) = (encode s).size + depth p) := by
  induction p with
  | ret x =>
    refine ⟨fun i hi => ?_,0,Nat.zero_lt_one,rfl⟩
    rw [time_ret] at hi
    rw [show i = 0 by omega]
    exact le_refl _
  | step f ih =>
    obtain ⟨h,i,hi,he⟩ := ih () s
    rw [depth,time_step]
    refine ⟨?_,i+1,Nat.succ_lt_succ hi,?_⟩
    · rintro (_|j) hj
      · exact Nat.le_add_right ..
      rw [iterate_succ_apply,Code.next]
      exact h j (Nat.lt_of_succ_lt_succ hj)
    · rwa [iterate_succ_apply,Code.next]
  | call p k ih hk =>
    obtain ⟨hp,i,hi,ei⟩ := ih (.push k s)
    obtain ⟨hf,j,hj,ej⟩ := hk p.val s
    simp only [encode,Array.size_push] at hp ei
    have join (m : ℕ) : Code.next^[m+p.time] (.run p (.push k s)) =
        Code.next^[m] (.run (k p.val) s) := by
      rw [iterate_add_apply,(p.running _).1,resume]
    have ht : (Code.call p k).time = p.time + (k p.val).time + 1 := rfl
    rw [depth,ht]
    constructor
    · rintro (_|m) hm
      · exact Nat.le_add_right ..
      rw [iterate_succ_apply,Code.next]
      by_cases h : m < p.time
      · have := hp m h
        omega
      · rw [← Nat.sub_add_cancel (show p.time ≤ m by omega),join]
        have := hf (m-p.time) (by omega)
        omega
    · rcases le_total (depth p+1) (depth (k p.val)) with h|h
      · refine ⟨j+p.time+1,by omega,?_⟩
        rw [iterate_succ_apply,Code.next,join,ej,max_eq_right h]
      · refine ⟨i+1,by omega,?_⟩
        rw [iterate_succ_apply,Code.next,ei,max_eq_left h]
        omega

theorem live_bound (p : Code α) (i : ℕ) :
    live (Code.next^[i] (.run p .nil)) ≤ depth p := by
  by_cases h : i < p.time
  · simpa [encode] using (live_exact p .nil).1 i h
  rw [← Nat.sub_add_cancel (show p.time ≤ i by omega),iterate_add_apply,p.first.1,
    iterate_fixed (show Code.next (.done p.val) = .done p.val from rfl)]
  exact Nat.zero_le _

theorem simulate_depth (high : Control.Last w) (p : Code α) (h : depth p < 2^w) (t : ℕ) :
    Matches ((tickAt high)^[t] (start w p)) (Code.next^[t] (.run p .nil)) := by
  induction t with
  | zero => exact .run p .nil (Nat.two_pow_pos _)
  | succ t ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact ih.advance high (by rw [← iterate_succ_apply' (Code.next (α := α))]; exact (live_bound p _).trans_lt h)

theorem simulate (high : Control.Last w) (p : Code α) (h : p.time < 2^w) (t : ℕ) :
    Matches ((tickAt high)^[t] (start w p)) (Code.next^[t] (.run p .nil)) :=
  simulate_depth high p ((depth_lt_time p).trans h) t

theorem peak (high : Control.Last w) (p : Code α) (h : depth p < 2^w) :
    (∀ i, (sp ((tickAt high)^[i] (start w p))).val ≤ depth p) ∧
    (∃ i < p.time, (sp ((tickAt high)^[i] (start w p))).val = depth p) := by
  obtain ⟨i,hi,he⟩ := (live_exact p .nil).2
  refine ⟨fun t => ((simulate_depth high p h t).pointer).trans_le (live_bound p t),
    i,hi,(simulate_depth high p h i).pointer.trans ?_⟩
  simpa [encode] using he

theorem first_depth (high : Control.Last w) (p : Code α) (h : depth p < 2^w) :
    (tickAt high)^[p.time] (start w p) = .done p.val ∧
    ∀ i < p.time, (tickAt high)^[i] (start w p) ≠ .overflow ∧
      ∀ y, (tickAt high)^[i] (start w p) ≠ .done y := by
  constructor
  · have hm := simulate_depth high p h p.time
    rw [p.first.1] at hm
    generalize (tickAt high)^[p.time] (start w p) = z at hm ⊢
    cases hm
    rfl
  intro i hi
  have he := simulate_depth high p h i
  have hn := p.first.2 i hi
  generalize (tickAt high)^[i] (start w p) = z at he ⊢
  generalize Code.next^[i] (.run p .nil) = c at he hn
  cases he with
  | run => exact ⟨by simp,by simp⟩
  | done x => exact (hn x rfl).elim

theorem first (high : Control.Last w) (p : Code α) (h : p.time < 2^w) :
    (tickAt high)^[p.time] (start w p) = .done p.val ∧
    ∀ i < p.time, (tickAt high)^[i] (start w p) ≠ .overflow ∧
      ∀ y, (tickAt high)^[i] (start w p) ≠ .done y :=
  first_depth high p ((depth_lt_time p).trans h)

/-- Tail recursion on the remaining countdown. A caller can recover
the elapsed time by one subtraction on exit. -/
def dispatch (high : Control.Last w) : ℕ → Machine w α → ℕ × Machine w α
  | 0, z => (0,z)
  | i+1, z =>
    match z with
    | .run .. => dispatch high i (tickAt high z)
    | _ => (i+1,z)

theorem dispatch_first (high : Control.Last w) (z : Machine w α) (x : α)
    {t r : ℕ} (h : t ≤ r) (halt : (tickAt high)^[t] z = .done x)
    (before : ∀ i < t, (tickAt high)^[i] z ≠ .overflow ∧
      ∀ y, (tickAt high)^[i] z ≠ .done y) :
    dispatch high r z = (r-t,.done x) := by
  induction t generalizing r z with
  | zero =>
    change z = .done x at halt
    subst z
    cases r <;> rfl
  | succ t ih =>
    cases r with
    | zero => exact (Nat.not_succ_le_zero t h).elim
    | succ r =>
      have h₀ := before 0 (Nat.zero_lt_succ _)
      rw [iterate_zero_apply] at h₀
      cases z with
      | overflow => exact (h₀.1 rfl).elim
      | done y => exact (h₀.2 y rfl).elim
      | run p a fits ok =>
        rw [Nat.succ_sub_succ_eq_sub]
        apply ih (tickAt high (.run p a fits ok)) (Nat.le_of_succ_le_succ h)
        · rwa [← iterate_succ_apply]
        intro i hi
        rw [← iterate_succ_apply]
        exact before _ (Nat.succ_lt_succ hi)

theorem dispatch_exact (high : Control.Last w) (p : Code α) (h : p.time < 2^w) :
    dispatch high high.val.val (start w p) = (high.val.val-p.time,.done p.val) :=
  dispatch_first high _ _ (by have := high.property; omega : p.time ≤ high.val.val)
    (first high p h).1 (first high p h).2

private def unwrap (z : Machine w α) (ok : ∃ x, z = .done x) : α :=
  match z with
  | .done x => x
  | .run .. => False.elim (by obtain ⟨x,h⟩ := ok; contradiction)
  | .overflow => False.elim (by obtain ⟨x,h⟩ := ok; contradiction)

private theorem unwrap_eq (x : α) (z : Machine w α) (ok : ∃ y, z = .done y)
    (h : z = .done x) : unwrap z ok = x := by subst z; rfl

/-- Only the hardware limit and the actual program are used at run time.
The time hypothesis, type casts and simulation proofs erase. -/
def runWith (high : Control.Last w) (p : Code α) (h : p.time < 2^w) : α × ℕ :=
  let r := dispatch high high.val.val (start w p)
  (unwrap r.2 ⟨p.val,by simp only [r,dispatch_exact high p h]⟩,high.val.val-r.1)

theorem runWith_eq (high : Control.Last w) (p : Code α) (h : p.time < 2^w) :
    runWith high p h = (p.val,p.time) := by
  refine Prod.ext (unwrap_eq _ _ _ ?_) ?_
  · rw [dispatch_exact high p h]
  · change high.val.val - (dispatch high high.val.val (start w p)).1 = p.time
    rw [dispatch_exact high p h]
    dsimp
    have := high.property
    omega

/-! ## Exact numbers of array operations

Weighting each kind of access separately also gives the cost for any
fixed linear combination of pushes, last-cell reads and pops.
The array size is metadata, so reading it touches no frame cell.
-/

def calls : {α : Type} → Code α → ℕ
  | _, .ret _ => 0
  | _, .step f => calls (f ())
  | _, .call p k => calls p + calls (k p.val) + 1

theorem calls_bound (p : Code α) : 2*calls p + 1 ≤ p.time := by
  induction p with
  | ret => exact le_rfl
  | step f ih =>
    rw [calls,time_step]
    exact (ih ()).trans (Nat.le_succ _)
  | call p k ih hk =>
    change 2*(calls p + calls (k p.val) + 1) + 1 ≤ p.time + (k p.val).time + 1
    have := hk p.val
    omega

def bill {Z : Type*} (step : Z → Z) (price : Z → ℕ) : ℕ → Z → ℕ
  | 0, _ => 0
  | n+1, z => price z + bill step price n (step z)

private theorem bill_add {Z : Type*} (f : Z → Z) (u : Z → ℕ) (m n : ℕ) (z : Z) :
    bill f u (m+n) z = bill f u m z + bill f u n (f^[m] z) := by
  induction m generalizing z with
  | zero => simp [bill]
  | succ m ih =>
    rw [Nat.succ_add,bill,ih,bill,iterate_succ_apply,Nat.add_assoc]

private theorem bill_congr {Z Y : Type*} {f : Z → Z} {g : Y → Y}
    {u : Z → ℕ} {v : Y → ℕ} {z : Z} {y : Y}
    (h : ∀ i, u (f^[i] z) = v (g^[i] y)) (t : ℕ) :
    bill f u t z = bill g v t y := by
  induction t generalizing z y with
  | zero => rfl
  | succ t ih =>
    rw [bill,bill,show u z = v y from h 0]
    exact congrArg (_ + ·) (ih (z := f z) (y := g y) fun i => by
      rw [← iterate_succ_apply,← iterate_succ_apply]; exact h _)

/-- Cost of the frame array primitives invoked by one tick. An overflow
attempt does not perform the push. -/
def cellOps (high : Control.Last w) (put get drop : ℕ) : Machine w α → ℕ
  | .run (.call ..) a _ _ => if a.size < high.val.val then put else 0
  | .run (.ret _) a _ _ => if a.size = 0 then 0 else get + drop
  | _ => 0

private def exitOps (get drop : ℕ) : Stack α β → ℕ
  | .nil => 0
  | .push .. => get + drop

private def abstractOps (put get drop : ℕ) : Config α → ℕ
  | .run (.call ..) _ => put
  | .run (.ret _) s => exitOps get drop s
  | .run (.step _) _ => 0
  | .done _ => 0

private theorem ops_match (high : Control.Last w) (put get drop : ℕ)
    {z : Machine w α} {q : Config α} (h : Matches z q) (room : live (Code.next q) < 2^w) :
    cellOps high put get drop z = abstractOps put get drop q := by
  cases h with
  | done => rfl
  | run p s _ =>
    cases p with
    | step => rfl
    | call p k =>
      simp only [Code.next,live,encode,Array.size_push] at room
      have hlt : (encode s).size < high.val.val := by have := high.property; omega
      simp only [cellOps,abstractOps,if_pos hlt]
    | ret => cases s <;> simp [cellOps,encode,abstractOps,exitOps]

private theorem abstract_bill (p : Code β) (s : Stack α β) (put get drop : ℕ) :
    bill Code.next (abstractOps put get drop) p.time (.run p s) =
      calls p * (put + get + drop) + exitOps get drop s := by
  induction p with
  | ret => simp [Code.time_ret,bill,abstractOps,calls]
  | step f ih =>
    rw [time_step,bill,abstractOps,Code.next,Nat.zero_add,calls]
    exact ih () s
  | call p k ih hk =>
    have ht : (Code.call p k).time = p.time + (k p.val).time + 1 := rfl
    rw [ht,bill,abstractOps,Code.next,bill_add,(p.running _).1,resume,
      ih,hk,exitOps,calls,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega

theorem cell_ops_exact (high : Control.Last w) (p : Code α) (h : depth p < 2^w)
    (put get drop : ℕ) :
    bill (tickAt high) (cellOps high put get drop) p.time (start w p) =
      calls p * (put + get + drop) := by
  trans bill Code.next (abstractOps put get drop) p.time (.run p .nil)
  · apply bill_congr
    intro i
    exact ops_match high _ _ _ (simulate_depth high p h i)
      (by rw [← iterate_succ_apply' (Code.next (α := α))]; exact (live_bound p _).trans_lt h)
  rw [abstract_bill]
  rfl

end DFVS.Indexed.ArrayStack
