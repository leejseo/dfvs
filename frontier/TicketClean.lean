import TicketWitness

/-! # A graph worker can use all high scratch registers -/
namespace DFVS.Flat.TicketPatch
open Cslib.WordRAM Link
open Induce (Mem)
open Indexed (Mask)
open Slots (width Words)

variable {V : Type} [Fintype V] [DecidableEq V] {q K h b w t k pc n : ℕ} {T B C D : Mem}
    {F : Reg} {v : Data 48} {s : State TicketCore.R} {y z : Data R} {A : Segment R}
    {Q : Code} {H : Indexed.Data V} {W : Mask V} {key : V → ℕ} {P : Witness h b}

structure Post (q K : ℕ) (T C D : Mem) (x : Option (Mask V)) (y z : Data R) : Prop where
  mem : z.mem = joint q K T C D
  flag : z.regs 64 = LinkTrial.bit x
  keep : ∀ i : Fin R, i.val < 168 → i ≠ 64 → z.regs i = y.regs i

def Worker (A : Segment R) (w q K h b : ℕ) (key : V → ℕ) (H : Indexed.Data V)
    (W : Mask V) (T : Mem) (F : Reg) (k : ℕ) (P : Witness h b) : Prop :=
  ∀ {B C : Mem} {s : State TicketCore.R} {y : Data R} {x : RamTicket.Outer h b}
    {p : Profile h b} {u : p.Ticket},
      Header q h b H F → Window (V := V) q K h T F (B,none) s y → Loaded w y x p u →
      TicketSearch.Attempt q key H W ⟨p,u⟩ B C → P ⟨p,u⟩ B C → y.Bounded w →
      ∃ z m, m ≤ k*TicketSearch.fee H W none (⟨p,u⟩ : Branch h b) ∧
        A.RunsTo w y z m ∧ Post q K T C s.data.mem (H.visit W none (⟨p,u⟩ : Branch h b)).val y z

def zeros : Fin 128 → Relocate.Arg 168 := fun _ => .lit 0

def clear : Segment R :=
  ⟨128,fun _ => Relocate.setup (n:=168) (m:=128) zeros,fun _ => Relocate.len zeros⟩

theorem clear_good : clear.Good := fun _ => setup_fixed zeros

def envelope (A : Segment R) := block (A.seq clear)

theorem envelope_good (h : A.Good) : (envelope A).Good :=
  block_good (h.seq clear_good)

theorem envelope_size (A : Segment R) : (envelope A).size = 1499+A.size := by
  rw [envelope,size]
  change 1371+(A.size+128) = _
  omega

omit [Fintype V] [DecidableEq V] in
theorem Post.clear {x : Option (Mask V)} (post : Post q K T C D x y z)
    (clean : ∀ i : Fin R, 168 ≤ i.val → y.regs i = 0) (w : ℕ) :
    TicketPatch.clear.RunsTo w z (reply q K T C D x y) 128 := by
  let F := fun i : Fin 168 => z.regs (Fin.castAdd 128 i)
  let B := fun j : Fin 128 => z.regs (Fin.natAdd 168 j)
  have before : Relocate.pair F B z.mem = z := by
    refine Data.ext ?_ rfl
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp only [Relocate.pair,Fin.append_left,F]
    · intro j; simp only [Relocate.pair,Fin.append_right,B]
  have after : Relocate.pair F (fun _ : Fin 128 => 0) z.mem = reply q K T C D x y := by
    refine Data.ext ?_ post.mem
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [Relocate.pair,Fin.append_left,F,reply,Data.set_regs]
      by_cases e : Fin.castAdd 128 j = 64
      · rw [e,Function.update_self,post.flag]
      rw [Function.update_of_ne e,post.keep _ j.isLt e]
    · intro j
      have h : 168 ≤ (Fin.natAdd 168 j).val := Nat.le_add_right _ _
      have e : Fin.natAdd 168 j ≠ (64 : Fin R) := by intro e; rw [e] at h; contradiction
      simp only [Relocate.pair,Fin.append_right,reply,Data.set_regs,
        Function.update_of_ne e,clean _ h]
  intro Q pc code
  have place : Relocate.At Q pc (Relocate.setup (n:=168) (m:=128) zeros) := fun _ _ e => code e
  have go := Relocate.setup_run place F B (fun _ => 0) z.mem (fun _ => rfl) (fun _ => fits_zero w)
  rw [before,after] at go
  exact go

theorem Trip.worker {s z : State R}
    (tr : Trip w q K h b key H W T F Q (A.seq clear) P s z n)
    (graph : Worker A w q K h b key H W T F k P) (hs : s.data.Bounded w) :
    ∃ m ≤ (k+128)*n, Runs w Q s z m := by
  induction tr with
  | run go => exact ⟨_,Nat.le_mul_of_pos_left _ (by omega),go⟩
  | @test pc B C state y x p u loc args win loaded act aux =>
    obtain ⟨z,m,le,go,post⟩ := graph args win loaded act aux hs
    have path := (go.seq (post.clear win.clean w)) loc
    refine ⟨_,?_,path⟩
    have h : 1 ≤ TicketSearch.fee H W none (⟨p,u⟩ : Branch h b) := by
      exact Nat.succ_pos _
    rw [Nat.add_mul]
    omega
  | seq _ _ a b =>
    obtain ⟨m,le,go⟩ := a hs
    obtain ⟨v,lt,next⟩ := b (go.bounded hs)
    rw [Nat.mul_add]
    exact ⟨m+v,Nat.add_le_add le lt,go.trans next⟩

end DFVS.Flat.TicketPatch
