import LinkCycle

/-! # Preserving the header and the graph archive during carries -/
namespace DFVS.Flat.LinkCarry
open Cslib.WordRAM
open Link (At Segment Layout Frame View loc)
open LinkTrial (trial Header)
open Slots (width Words)
open WorkMemory (pair)
open Induce (Mem)
open SubsetLoop (atPC)
variable {V : Type} {d : Indexed.Data V} {q i pc g j n h u b : ℕ}
    {Q : Program .standard 48} {worker : Segment 48} {key : V → ℕ} {A M N : Mem}
    {x y z : Data 48} {s t : State 7}

theorem protect (f : Frame layout (width q) 0 x y) (a : Fin 48)
    (ha : a.val ≤ 30 ∨ a.val = 47) : y.regs a = x.regs a := by
  apply f.regs
  · have : layout.temp.val = 46 := rfl
    intro e; rw [e] at ha; omega
  intro r e
  rw [e] at ha
  change 38+r.val ≤ 30 ∨ 38+r.val = 47 at ha
  omega

theorem after (k : Header x d q i g j) (f : Frame layout (width q) 0 x y) :
    Header y d q i g j :=
  ⟨(protect f 21 (by decide)).trans k.cap,(protect f 22 (by decide)).trans k.verts,
    (protect f 23 (by decide)).trans k.arcs,(protect f 24 (by decide)).trans k.src,
    (protect f 25 (by decide)).trans k.bits,(protect f 26 (by decide)).trans k.mask,
    (protect f 27 (by decide)).trans k.budget,(protect f 28 (by decide)).trans k.result,
    (protect f 29 (by decide)).trans k.diag,(protect f 30 (by decide)).trans k.stop⟩

theorem preserve (s : Live q i g j d key t x A h)
    (f : Frame layout (width q) 0 x y) (v : View layout (width q) 0 z' y) :
    y.mem = pair (width q) z'.mem A := by
  funext a
  by_cases ha : Fits (width q) a
  · rw [WorkMemory.low ha]
    have := v.mem _ ha; rwa [Nat.zero_add] at this
  rw [f.mem a (.inr (by unfold Fits at ha; omega)),s.mem]
  simp only [pair,if_neg (show ¬a < 2^width q from ha)]

theorem carry (k : Block Q pc worker) (st : Live q i g j d key s x A h)
    (hs : s.pc = 1) (hu : u < q) (mem : t.data.mem = Function.update s.data.mem u b)
    (r : Runs (width q) SubsetLoop.program s t 7) :
    ∃ z, Runs (width q+1) Q ⟨loc pc s.pc,x⟩ ⟨loc pc t.pc,z⟩ 14 ∧
      Live q i g j d key t z A h := by
  have rm : 0+2^width q ≤ 2^(width q+1) := by rw [pow_succ]; omega
  obtain ⟨z,run,v,fr⟩ := k.linked.runs rm fixed.2.2 st.small st.view (carries r hs le_rfl).1
  have graph := st.graph.frame (N:=t.data.mem) (fun a ha => by
    rw [mem,Function.update_of_ne (by omega)])
  exact ⟨z,run,after st.header fr,preserve st fr v,(protect fr 47 (by decide)).trans st.saved,
    st.words,r.bounded st.small,graph,v⟩

end DFVS.Flat.LinkCarry
