import RecAttachTrace

/-! # Closing recursive control, restoration and ticket enumeration -/
namespace DFVS.Flat.RecAttach
open Cslib.WordRAM
open Link (Segment Arg At Fixed)
open Slots (Words width)
open Induce (Mem)
open RecRAM (upper K bits digits Image Entry response)
open WorkMemory (pair)
open Indexed (Mask oracleFree)

variable {q b k j f n c site pc : ℕ} {B C D T N : Mem}
  {x : Data 48} {y z : Data 345} {a : Segment 64} {G : Segment 296}
  {Q : Program .standard 345} {V : Type} {key : V → ℕ} {d : Indexed.Data V} {W : Mask V}

def program (a : Segment 64) (site : ℕ) (G : Segment 296) :=
  RecRAM.packed (worker a site G)

theorem size (a : Segment 64) (site : ℕ) (G : Segment 296) :
    (program a site G).length = 10489 + 2*a.size + G.size := by
  rw [program,RecRAM.packed_size,worker_size]
  omega

theorem fixed (h : Back.Solves a site) (hg : G.Good) : Fixed (program a site G) :=
  RecRAM.packed_good (worker_good h.1 hg)

theorem solver (es : List (Fin n × Fin n)) (k : ℕ)
    (h : Back.Solves a site) (work : TicketBack.Implements G (n+es.length+1) (K (min k n)) c) :
    let q := n+es.length+1
    let b := min k n
    let t := (2123*(c+128)+2)*(2^(k*logStar k+272*(k+1))*q)
    ∃ z u, Runs (bits q b) (program a site G) (State.init (Dedup.input es k)) ⟨8910,z⟩ u ∧
      run (bits q b) (program a site G) t (State.init (Dedup.input es k)) =
        some (z.regs (upper 41),u+1) ∧
      z.Bounded (bits q b) ∧
      Compression.Minimum (Indexed.relation n es) k
        ⟨(Slots.answer n es.length z.mem (z.regs (upper 41))).map Indexed.read,u+1⟩ ∧
      u+1 ≤ t :=
  RecRAM.packed_solver es k (callback h work)

theorem exponential {l : ℕ} (hc : c ≤ 2^(l*(k+1))) :
    (2123*(c+128)+2)*(2^(k*logStar k+272*(k+1))*q) ≤
      2^(k*logStar k+(291+l)*(k+1))*q := by
  have pos : 0 < 2^(l*(k+1)) := Nat.two_pow_pos _
  have hc' : 2123*(c+128)+2 ≤ 2^(19+l*(k+1)) := by rw [pow_add]; omega
  rw [← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply le_trans (Nat.mul_le_mul_right _ hc')
  rw [← pow_add,Nat.add_mul 291]
  clear hc' hc pos
  apply Nat.pow_le_pow_right Nat.two_pos
  omega

end DFVS.Flat.RecAttach
