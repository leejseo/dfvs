import DFVS.RamEnd
import DFVS.RamStack

/-!
# The address space of a run

An allocation can use the transition number and a constant local
index as its block name. A block has room for a direct-address table
on ordered pairs, including the tags of the auxiliary networks.
Unused locations need no initialization. This layout deliberately
allows the machine never to reclaim an address.
-/
namespace DFVS.Indexed
open Control Function

structure Size where
  n : ℕ
  m : ℕ
  k : ℕ

namespace Size
variable (s : Size)

def volume := s.n+s.m+1
def exponent := s.k*logStar s.k+264*(s.k+1)
def limit := bound s.n s.m s.k
def stride := 32*(s.volume+s.k+1)^2
def bits := s.exponent+2*s.k+3*s.volume.log2+18

theorem volume_pos : 0 < s.volume := Nat.succ_pos _
theorem limit_eq : s.limit = 2^s.exponent*s.volume := rfl

theorem volume_fit : s.volume < 2^(s.volume.log2+1) :=
  (Nat.log2_lt s.volume_pos.ne').mp (Nat.lt_succ_self _)

theorem stride_fit : s.stride < 2^(5+2*(s.volume.log2+s.k+2)) := by
  have hv := s.volume_fit
  have hk : s.k+1 ≤ 2^s.k := Nat.lt_two_pow_self
  have ha : s.volume+s.k+1 < 2^(s.volume.log2+s.k+2) := by
    have h₁ : 2^(s.volume.log2+1) ≤ 2^(s.volume.log2+s.k+1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h₂ : 2^s.k ≤ 2^(s.volume.log2+s.k+1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [show s.volume.log2+s.k+2 = (s.volume.log2+s.k+1)+1 by omega,pow_succ]
    omega
  rw [stride,pow_add 2 5,mul_comm 2 (s.volume.log2+s.k+2),pow_mul]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left ha (by decide)) (by decide)

theorem limit_fit : s.limit < 2^(s.exponent+s.volume.log2+1) := by
  rw [limit_eq,add_assoc,pow_add]
  exact Nat.mul_lt_mul_of_pos_left s.volume_fit (Nat.two_pow_pos _)

theorem room : (s.limit+1)*64*s.stride < 2^s.bits := by
  have h₁ : (s.limit+1)*64 ≤ 2^(s.exponent+s.volume.log2+1+6) := by
    rw [pow_add 2 _ 6]
    exact Nat.mul_le_mul_right _ s.limit_fit
  refine (Nat.mul_lt_mul_of_pos_left s.stride_fit (by omega : 0 < (s.limit+1)*64)).trans_le
    ((Nat.mul_le_mul_right _ h₁).trans ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold bits; omega)

theorem clock_fit : s.limit < 2^s.bits := s.limit_fit.trans_le
  (Nat.pow_le_pow_right (by decide) (by unfold bits; omega))

theorem offset_fit : s.stride < 2^s.bits := s.stride_fit.trans_le
  (Nat.pow_le_pow_right (by decide) (by unfold bits exponent; omega))


abbrev Cell := Fin (s.limit+1) × Fin 64 × Fin s.stride

private def combine {a b : ℕ} (i : Fin a) (j : Fin b) : Fin (a*b) :=
  ⟨i.val*b+j.val,by
    have := Nat.mul_le_mul_right b i.isLt
    rw [Nat.succ_mul] at this
    omega⟩

private theorem combine_inj {a b : ℕ} {i x : Fin a} {j y : Fin b}
    (e : combine i j = combine x y) : i = x ∧ j = y := by
  have he : i.val*b+j.val = x.val*b+y.val := congrArg Fin.val e
  have hx : i.val = x.val := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have := Nat.mul_le_mul_right b h
      rw [Nat.succ_mul] at this
      omega
    · have := Nat.mul_le_mul_right b h
      rw [Nat.succ_mul] at this
      omega
  rw [hx] at he
  exact ⟨Fin.ext hx,Fin.ext (by omega)⟩

def address (x : s.Cell) : Word s.bits :=
  Fin.castLE s.room.le (combine (combine x.1 x.2.1) x.2.2)

theorem address_eq (x : s.Cell) :
    (s.address x).val = (x.1.val*64+x.2.1.val)*s.stride+x.2.2.val := rfl

private theorem pack_inj {a b c t : ℕ} (h : a*b*c ≤ t) :
    Injective (fun x : Fin a × Fin b × Fin c =>
      Fin.castLE h (combine (combine x.1 x.2.1) x.2.2)) := by
  rintro ⟨i,a,k⟩ ⟨j,b,l⟩ e
  have he := congrArg Fin.val e
  have he' : combine (combine i a) k = combine (combine j b) l := Fin.ext he
  obtain ⟨hmid,rfl⟩ := combine_inj he'
  obtain ⟨rfl,rfl⟩ := combine_inj hmid
  rfl

theorem separate : Injective s.address := pack_inj s.room.le

theorem write {T : Type*} (ram : Word s.bits → T) (x : s.Cell) (v : T) :
    (update ram (s.address x) v) ∘ s.address = update (ram ∘ s.address) x v := by
  funext y
  by_cases he : y = x
  · simp [he]
  simp [update_of_ne he,update_of_ne (s.separate.ne he)]

end Size
end DFVS.Indexed
