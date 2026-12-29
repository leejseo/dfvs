import RecWide

/-! # Substitution of the worker into the controller trace -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Segment Arg At Fixed)
open Slots (Words width)
open Induce (Mem)
open TicketPatch (joint)
variable {w q b i j u n c : ℕ} {B D : Mem}
  {x z : Data 48} {s t : State 48} {y v : Data 345}
  {Q : Program .standard 345} {worker : Segment 345}

open Indexed (Mask oracleFree)
open Induce (Marks)

abbrev Relation345 := State 345 → State 345 → ℕ → Prop

/-- A proof for an open worker may retain a more detailed trace relation.
For a closed worker take the relation to be the actual instruction run. -/
structure Implements (T : Relation345) (Q : Program .standard 345) (worker : Segment 345)
    (q b c : ℕ) : Prop where
  code : ∀ {x z n}, Runs (bits q b) Q x z n → T x z n
  trans : ∀ {x y z n m}, T x y n → T y z m → T x z (n+m)
  service : ∀ {V : Type} [Fintype V] [DecidableEq V] {key : V → ℕ} {d : Indexed.Data V}
    {pc j f k : ℕ} {x : Data 48} {N B D : Mem} {W : Mask V} {y : Data 345},
    At Q pc (worker.code pc) →
    k ≤ b → b ≤ q → Entry q j f k key d x → Marks x.mem key W (7*q) (8*q) →
    Budgets.Execution q x.mem N key d W k →
    Words (width q) N → Slots.Keep x.mem N (Slots.stride q) (42*(q*q)) →
    Slots.Reply N key (d.restore oracleFree W k).val (7*q) →
    Image q b x B D y → y.Bounded (bits q b) →
    ∃ (z : Data 345) (B' D' : Mem) (u : ℕ), T ⟨pc,y⟩ ⟨pc+worker.size,z⟩ u ∧
      u ≤ c*Budgets.charge d W k ∧
      Image q b (response x N (d.restore oracleFree W k).val) B' D' z ∧ z.Bounded (bits q b)

theorem Callback.implements (h : Callback worker q b c) (Q : Program .standard 345) :
    Implements (Runs (bits q b) Q) Q worker q b c := by
  refine ⟨fun go => go,fun r s => r.trans s,?_⟩
  intro V ty eq key d pc j f k x N B D W y site limit bound entry mask ex words keep reply im hy
  obtain ⟨z,A,E,u,go,le,out⟩ := h limit bound entry mask ex words keep reply im hy
  exact ⟨z,A,E,u,go site,le,out,(go site).bounded hy⟩

variable {T : Relation345} {pc : ℕ}

theorem reset_clean {V : Type} {N : Mem} {a : Indexed.RecControl.Answer V}
    (h : Clean q 8600 x) (hq : 0 < q) (hm : Words (width q) N) :
    Clean q 8601 (response x N a) := by
  refine ⟨?_,hm⟩
  intro r hr
  by_cases e : r = 41
  · subst r
    simp only [response,Data.set,Function.update_self]
    apply (Pivot.room hq).of_le
    cases a.isSome <;> simp; omega
  simp only [response,Data.set,Function.update_of_ne e]
  exact h.regs r hr

set_option maxHeartbeats 1100000 in
theorem substitute (site : Placed Q pc worker) (impl : Implements T Q worker q b c)
    (limit : b ≤ q) (tr : Visits q b inner 0 hole s t n)
    (ys : Image q b s.data B D y) (clean : Clean q s.pc s.data) (bound : y.Bounded (bits q b)) :
    ∃ (z : Data 345) (B' D' : Mem) (u : ℕ), T ⟨pc+s.pc,y⟩ ⟨pc+t.pc,z⟩ u ∧
      u ≤ (c+2)*n ∧ Image q b t.data B' D' z ∧ Clean q t.pc t.data ∧ z.Bounded (bits q b) := by
  induction tr generalizing y B D with
  | boot bad => contradiction
  | code go =>
    obtain ⟨z,r,post,out⟩ := site.lift ys clean go
    exact ⟨z,B,D,_,impl.code r,Nat.le_mul_of_pos_left _ (by omega),out,post,r.bounded bound⟩
  | @call V ty eq key d j f k x N W localLimit _ entry mask ex words keep reply =>
    have enter : Runs (bits q b) Q ⟨pc+8600,y⟩ ⟨pc+8603,y⟩ 1 := .single (step_jump (s := ⟨pc+8600,y⟩) site.call)
    obtain ⟨z,A,E,u,run,le,out,hz⟩ :=
      impl.service site.service localLimit limit entry mask ex words keep reply ys bound
    have leave : Runs (bits q b) Q ⟨pc+8603+worker.size,z⟩ ⟨pc+8601,z⟩ 1 := .single (step_jump (s := ⟨pc+8603+worker.size,z⟩) site.back)
    refine ⟨z,A,E,_,impl.trans (impl.trans (impl.code enter) run) (impl.code leave),?_,
      out,reset_clean clean ex.positive words,hz⟩
    rw [Nat.add_mul]
    have pos : 0 < Budgets.charge d W k := by unfold Budgets.charge Restoration.charge; omega
    omega
  | seq _ _ l r =>
    obtain ⟨z,A,E,m,go,le,out,h,hz⟩ := l ys clean bound
    obtain ⟨v,F,G,t,run,lt,done,c,hv⟩ := r out h hz
    rw [Nat.mul_add]
    exact ⟨v,F,G,_,impl.trans go run,Nat.add_le_add le lt,done,c,hv⟩

end DFVS.Flat.RecRAM
