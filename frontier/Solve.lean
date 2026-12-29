import Boot
import DFS

/-!
# A complete fixed-instruction solver

The register machine has no clock or fuel register. We bound its execution
by counting search leaves, and use an upper bound as fuel for the Lean
interpreter. The interpreter reads the final table to deliver the witness.
-/
namespace DFVS.Flat.Search
open Cslib.WordRAM Indexed.Relax

variable {n w k d r : ℕ} {es : List (Fin n × Fin n)}
  {X : Finset (Fin n)} {z : Machine}

theorem leaf (hw : Bounds w n es.length) (hz : Ready es k d r X z) :
    To w z.pc z.data (Subtree es k d r 0 X) (treeTime n es.length 0 r) := by
  obtain ⟨M,i,a,b,u,hm,rfl⟩ := hz
  have h := trial (i := i) (a := a) (b := b) (u := u) (k := k) (d := d) (r := r)
    hw hm (initial es (labels_le X))
  rw [deletions_labels] at h
  refine h.bind (b := 6*n+3) (by simp [treeTime,leaves,Nat.add_assoc]) ?_
  intro y hy
  rcases hy with solved | ⟨hf,M',c',j,a',b',u',hm',rfl,rfl⟩
  · exact To.stop (.inl ⟨X,(ext_zero _ _ _).mpr rfl,solved⟩)
  refine (reset (k := k) (d := d) (r := r) (i := j) (a := a') (b := b') (u := u')
    hw hm').map fun t ht => .inr ⟨?_,ht⟩
  rintro ⟨Y,hY,hy⟩
  rw [(ext_zero _ _ _).mp hY] at hy
  exact hf hy

theorem unclip (h : Final es (min k n) z) : Final es k z := by
  rcases h with ⟨X,hx,hk,hm⟩ | ⟨hp,hv,hn⟩
  · exact .inl ⟨X,hx,hk.trans (min_le_left _ _),hm⟩
  refine .inr ⟨hp,hv,fun Y hY => hn Y (le_min hY ?_)⟩
  simpa using Finset.card_le_univ Y

def beforeHalt (n m k : ℕ) := 4*n+9 + phase n m (min k n) * (min k n+1)

theorem reach (es : List (Fin n × Fin n)) (k : ℕ) :
    To (width n es.length) 0 (Data.init (input es k)) (Final es k)
      (beforeHalt n es.length k) := by
  refine (boot es k).bind (b := phase n es.length (min k n)*(min k n+1)) le_rfl ?_
  intro s hs
  have hw := bounds n es.length
  exact (deepen hw (min_le_right k n) (leaf hw) (Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) hs).map fun _ => unclip

/-- An explicit upper bound that the interpreter can compute without
enumerating any masks. The sharper bound uses the binomial sum. -/
def cost (n m k : ℕ) :=
  let q := min k n
  4*n+9 + ((work n m+6*n+3+15*n)*min (2^n) ((n+1)^q)+5)*(q+1) + 1

theorem cost_le (n m k : ℕ) : beforeHalt n m k + 1 ≤ cost n m k := by
  unfold beforeHalt phase treeTime cost
  exact Nat.succ_le_succ (Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (leaves_bound n _)) _)) _)

def output (n : ℕ) (z : Machine) (v : ℕ) : Option (Vector ℕ n) :=
  if v = 1 then some (Vector.ofFn fun u : Fin n => z.data.mem (u.val+3)) else none

def drive (n w : ℕ) : ℕ → Machine → ℕ → Option (Vector ℕ n) × ℕ
  | 0, _, t => (none,t)
  | f+1, x, t =>
    match step w code x with
    | .next y => drive n w f y (t+1)
    | .halt v => (output n x v,t+1)
    | .fault => (none,t)

def solve (es : List (Fin n × Fin n)) (k : ℕ) : Option (Vector ℕ n) × ℕ :=
  drive n (width n es.length) (cost n es.length k) (.init (input es k)) 0

theorem drive_prefix (n : ℕ) {x y : Machine} {i : ℕ} (h : Runs w code x y i) :
    ∀ f t, drive n w (i+f) x t = drive n w f y (t+i) := by
  induction h with
  | refl => intro f t; simp
  | tail y z i _ he ih =>
    intro f t
    rw [show i+1+f = i+(f+1) by omega,ih,drive]
    unfold Next at he
    simp only [he,Nat.add_assoc]

theorem drive_halt {n : ℕ} {x y : Machine} {i v f : ℕ} (h : Runs w code x y i)
    (he : step w code y = .halt v) (hf : i+1 ≤ f) :
    drive n w f x 0 = (output n y v,i+1) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hf
  rw [show f = i+(j+1) by omega,drive_prefix _ h,drive,he]
  simp

def correct (es : List (Fin n × Fin n)) (k : ℕ) (ans : Option (Vector ℕ n)) : Prop :=
  (∀ f, ans = some f → Good es f.get ∧ (∀ v, f.get v ≤ 2*n+2) ∧
    let X := deletions f.get
    X.card ≤ k ∧ FVS (Indexed.relation n es) X ∧
    ∀ Y, FVS (Indexed.relation n es) Y → X.card ≤ Y.card) ∧
  (ans = none → ∀ Y : Finset (Fin n), Y.card ≤ k → ¬FVS (Indexed.relation n es) Y)

theorem final_output (w : ℕ) (h : Final es k z) :
    ∃ v, step w code z = .halt v ∧ v = (output n z v).isSome.toNat ∧
      correct es k (output n z v) := by
  rcases h with ⟨X,hx,hk,hmin⟩|⟨hp,hv,hn⟩
  · have hf := hx.sound
    obtain ⟨hp,hv,c,hm,hg,rfl,hs⟩ := hx
    have he : step w code z = .halt (z.data.regs 1) :=
      step_halt (i := 1) (by rw [hp]; rfl)
    rw [hv] at he
    refine ⟨1,he,rfl,?_,by simp [output]⟩
    intro f h
    simp [output] at h
    have hget : f.get = c := by
      subst f
      funext j
      simp [Vector.get,hm.get]
      rfl
    rw [hget]
    exact ⟨hg,hs,hk,hf,hmin⟩
  · have he : step w code z = .halt (z.data.regs 0) :=
      step_halt (i := 0) (by rw [hp]; rfl)
    rw [hv] at he
    exact ⟨0,he,rfl,by simp [output],fun _ => hn⟩

/-- Both the CSLib execution and the witness-producing interpreter start
from the graph alone. The instruction count includes the final halt. -/
theorem solve_spec (es : List (Fin n × Fin n)) (k : ℕ) :
    let w := width n es.length
    let s := State.init (r := 13) (input es k)
    let (ans,t) := solve es k
    let v := ans.isSome.toNat
    correct es k ans ∧ t ≤ beforeHalt n es.length k + 1 ∧ t ≤ cost n es.length k ∧
    Executes w code s v t ∧ run w code (cost n es.length k) s = some (v,t) := by
  obtain ⟨y,i,h,hi,hy⟩ := reach es k
  obtain ⟨v,hs,hv,ho⟩ := final_output (width n es.length) hy
  have hc := (Nat.succ_le_succ hi).trans (cost_le n es.length k)
  have he : Executes (width n es.length) code (State.init (input es k)) v (i+1) :=
    ⟨y,i,h,hs,rfl⟩
  have heq : solve es k = (output n y v,i+1) := drive_halt h hs hc
  rw [heq]
  exact ⟨ho,Nat.succ_le_succ hi,hc,hv ▸ he,by rw [← hv]; exact run_mono he.run_eq hc⟩

theorem bounded {i : ℕ} (h : Runs (width n es.length) code (State.init (input es k)) z i) :
    z.data.Bounded (width n es.length) :=
  h.bounded_init (input_fits es k)

end DFVS.Flat.Search
