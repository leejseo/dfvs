import DFVS.RamRegisters
import DFVS.RamAddress

/-!
# A bounded return stack and fresh addresses for the entire execution

The bit width is a parameter of the machine. Its step function does
not evaluate the formula used to choose a sufficient width. The first
register supplies the name of the next group of fresh blocks.
-/
namespace DFVS.Indexed
open Function Control

namespace Size
variable (s : Size)

theorem span_le : RamAddress.span s.n ≤ s.stride := by
  unfold RamAddress.span stride
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold volume; omega) _)

theorem bitwidth :
    s.bits ≤ s.k*logStar s.k+282*(s.k+1)+3*s.volume.log2 := by
  unfold bits exponent
  omega

def place (t : Fin (s.limit+1)) (j : Fin 64) (a : RamAddress.Addr s.n) : Word s.bits :=
  s.address (t,j,Fin.castLE s.span_le a)

theorem place_inj {t u : Fin (s.limit+1)} {i j : Fin 64} {a b : RamAddress.Addr s.n}
    (h : s.place t i a = s.place u j b) : t = u ∧ i = j ∧ a = b := by
  obtain ⟨ht,hv⟩ := Prod.mk.inj (s.separate h)
  obtain ⟨hi,hk⟩ := Prod.mk.inj hv
  exact ⟨ht,hi,Fin.ext (congrArg (@Fin.val s.stride) hk)⟩

theorem read_write {A : Type*} (M : Word s.bits → A) (x : A)
    (t u : Fin (s.limit+1)) (i j : Fin 64) (a b : RamAddress.Addr s.n) :
    (update M (s.place t i a) x) (s.place u j b) =
      if (u,j,b) = (t,i,a) then x else M (s.place u j b) := by
  by_cases e : s.place u j b = s.place t i a
  · obtain ⟨rfl,rfl,rfl⟩ := s.place_inj e
    simp
  · rw [update_of_ne e,if_neg]
    rintro eq
    obtain ⟨rfl,he⟩ := Prod.mk.inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact e rfl

end Size


namespace WordRAM
variable {α : Type} {w : ℕ}

abbrev State (w : ℕ) (α : Type) := Word w × Machine w α

def boot (p : Code α) (m : Bank w) : State w α :=
  (⟨0,Nat.two_pow_pos _⟩,start p m)

def stepAt (high : Last w) (z : State w α) : State w α :=
  let serial : Word w :=
    if e : z.1.val < high.val.val then
      ⟨z.1.val+1,by have := high.property; omega⟩
    else ⟨0,Nat.two_pow_pos _⟩
  (serial,tickAt high z.2)

def step : State w α → State w α := stepAt (ones w)

theorem stepAt_eq (high : Last w) : stepAt (α := α) high = step := by
  have e : high = ones w := Subtype.ext (Fin.ext (by
    have := high.property
    have := (ones w).property
    omega))
  rw [e]; rfl

theorem run (p : Code α) (m : Bank w) {t : ℕ} (ht : t < 2^w) :
    step^[t] (boot p m) = (⟨t,ht⟩,tick^[t] (start p m)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply',ih (by omega),iterate_succ_apply']
    have he : t < (ones w).val.val := by have := (ones w).property; omega
    simp only [step,stepAt,dif_pos he]
    rfl

theorem exact_run (p : Code α) (m : Bank w) (h : p.time < 2^w) :
    (step^[p.time] (boot p m)).2 = .done p.val ∧
    ∀ t < p.time, let z := step^[t] (boot p m)
      z.1.val = t ∧ z.2 ≠ .overflow ∧ ∀ y, z.2 ≠ .done y := by
  have hf := Control.first p m h
  constructor
  · rw [run p m h]; exact hf.1
  intro t ht
  rw [run p m (ht.trans h)]
  exact ⟨rfl,hf.2 t ht⟩


variable (n : ℕ) (es : List (Fin n × Fin n)) (k : ℕ)

/-- A stale frame is never consulted. Here is one possible initial bank. -/
def emptyBank (w : ℕ) : Bank w := fun _ => frame (fun u : Unit => Code.ret u)

def startDFVS (m : Bank w) := boot (dfvs n es k) m

/-- First halt from an arbitrary return bank. The width also supplies
disjoint names for all the blocks that can be issued before this halt.
The input list includes duplicates in both the time and width bounds. -/
theorem solver (m : Bank (Size.bits ⟨n,es.length,k⟩)) :
    let s : Size := ⟨n,es.length,k⟩
    let z := startDFVS n es k m
    s.bits ≤ k*logStar k+282*(k+1)+3*(n+es.length+1).log2 ∧
    Injective s.address ∧
    ∃ t ≤ 2^(k*logStar k+264*(k+1))*(n+es.length+1), ∃ ans,
      (step^[t] z).2 = .done ans ∧
      (∀ i < t, let r := step^[i] z
        r.1.val = i ∧ r.2 ≠ .overflow ∧ ∀ y, r.2 ≠ .done y) ∧
      (∀ X, ans = some X → (read X).card ≤ k ∧ FVS (relation n es) (read X) ∧
        ∀ Y, FVS (relation n es) Y → (read X).card ≤ Y.card) ∧
      (ans = none → ∀ Y, Y.card ≤ k → ¬ FVS (relation n es) Y) := by
  let s : Size := ⟨n,es.length,k⟩
  obtain ⟨⟨⟨hy,hn⟩,hm⟩,ht⟩ := dfvs_spec n es k
  have hf := exact_run _ m (ht.trans_lt s.clock_fit)
  refine ⟨s.bitwidth,s.separate,_,ht,_,hf.1,hf.2,fun X he => ?_,fun he => hn (by simp [he])⟩
  have eq : (dfvs n es k).val.map read = some (read X) := by simp [he]
  exact ⟨(hy _ eq).1,(hy _ eq).2,hm _ eq⟩

end WordRAM
end DFVS.Indexed
