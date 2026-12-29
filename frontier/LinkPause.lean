import LinkRoute

/-! # The two program counters of a disjoint call -/
namespace DFVS.Flat.LinkTrial
open Cslib.WordRAM
open Link (Segment At)
open GuessGuard (status)
open Indexed (Mask)
variable {V : Type} {d : Indexed.Data V} {j w t a pc : ℕ} {y u v z : Data 48}
  {W I : Mask V} {worker : Segment 48} {Q : Program .standard 48}

theorem branchOff {c : Cond 48} {A B : Segment 48}
    (h : At Q pc ((Segment.choose c A B).code pc)) (f : ¬c.Holds y) :
    Next w Q ⟨pc,y⟩ ⟨pc+1,y⟩ ∧ At Q (pc+1) (B.code (pc+1)) ∧
    ∀ z, Next w Q ⟨pc+1+B.size,z⟩ ⟨pc+(Segment.choose c A B).size,z⟩ := by
  refine ⟨?_,h.left.left.right,?_⟩
  · unfold Next
    rw [step_branch h.left.left.left.single,if_neg f]
  intro z
  have last := h.left.right
  simp only [List.length_append,List.length_cons,List.length_nil,B.length,← Nat.add_assoc] at last
  rw [show pc+(Segment.choose c A B).size = pc+1+B.size+1+A.size by
    unfold Segment.choose; simp; omega]
  exact step_jump last.single

def target (pc : ℕ) := pc+check.size+1+1+outgoing.size

theorem target_eq (pc : ℕ) : target pc = pc+325 := by
  change pc+58+1+1+265 = _
  omega

theorem pause (h : At Q pc ((trial worker).code pc))
    (run : check.RunsTo w y u t) (s : Status u d W I j)
    (e : status d W j I ≠ 0) (f : status d W j I ≠ 1)
    (setup : outgoing.RunsTo w u v a) :
    Runs w Q ⟨pc,y⟩ ⟨target pc,v⟩ (t+1+1+a) ∧
    At Q (target pc) (worker.code (target pc)) ∧
    ∀ {l z r}, incoming.RunsTo w l z r →
      Runs w Q ⟨target pc+worker.size,l⟩ ⟨pc+(trial worker).size,z⟩ (r+1+1) := by
  have nz : ¬(Cond.eq 31 0).Holds u := by
    change u.regs 31 ≠ u.regs 0; rwa [s.result,s.zero]
  have ne : ¬(Cond.eq 31 1).Holds u := by
    change u.regs 31 ≠ u.regs 1; rwa [s.result,s.one]
  obtain ⟨head,tail⟩ := Segment.split h
  unfold route at tail
  obtain ⟨first,b₁,last⟩ := branchOff (w:=w) tail nz
  obtain ⟨second,b₂,ret⟩ := branchOff (w:=w) b₁ ne
  obtain ⟨code,mergeCode⟩ := Segment.split b₂
  obtain ⟨pre,work⟩ := Segment.split code
  refine ⟨(((run head).trans (.single first)).trans (.single second)).trans (setup pre),work,?_⟩
  intro l z r back
  have tailRun := (back mergeCode)
  change Runs _ _ ⟨_+_+((outgoing.seq worker).size),_⟩ _ _ at tailRun
  simp only [Segment.seq,← Nat.add_assoc] at tailRun
  have v1 := ret z
  have v2 := last z
  simp only [Segment.seq,Segment.choose,← Nat.add_assoc] at v1 v2
  unfold target trial
  simp only [Segment.seq,route,Segment.choose,← Nat.add_assoc]
  exact (tailRun.trans (.single v1)).trans (.single v2)

end DFVS.Flat.LinkTrial
