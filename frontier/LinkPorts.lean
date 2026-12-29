import LinkCall

/-!
# Three return addresses for a controller in a larger register file

Each abstract port points to a two-word jump slot. A call dispatches
to a relocatable segment and returns by a direct jump. No table entry
or return address is stored in the graph memory.
-/
namespace DFVS.Flat.LinkPorts
open Cslib.WordRAM
open Link (Layout Segment At Linked loc compile Fixed Arg)

variable {r R w W u v k n pc t : ℕ} {L : Layout r R} {P : Program .standard r}
  {A B C : Segment R} {Q : Program .standard R} {y z : Data R}

def body (A : Segment R) (target : ℕ) : Segment R where
  size := A.size+1
  code pc := A.code pc ++ [.jump target]
  length pc := by rw [List.length_append,A.length]; rfl

def slot (R dest : ℕ) : Segment R where
  size := 2
  code _ := [.jump dest,.jump dest]
  length _ := rfl

def Reach (Q : Program .standard R) (p b : ℕ) (A : Segment R) :=
  ∀ ⦃w n y z⦄, A.RunsTo w y z n → Runs w Q ⟨p,y⟩ ⟨b,z⟩ (n+2)

theorem reach {j : ℕ} (s : At Q u ((slot R pc).code u))
    (a : At Q pc ((body A j).code pc)) : Reach Q u j A := by
  intro w n y z h
  have ha : At Q pc (A.code pc ++ [.jump j]) := a
  have last := ha.right.single
  rw [A.length] at last
  have f : Runs w Q ⟨u,y⟩ ⟨pc,y⟩ 1 :=
    .single (step_jump (s := ⟨u,y⟩) (t := pc) s.cons.1)
  rw [show n+2 = 1+n+1 by omega]
  exact (f.trans (h ha.left)).tail _ _ _ _ (step_jump (s := ⟨pc+A.size,z⟩) last)

theorem body_good (h : A.Good) (j : ℕ) : (body A j).Good := by
  intro pc
  apply (h pc).append
  simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth]

theorem slot_good (R j : ℕ) : (slot R j).Good := by
  intro pc
  simp [slot,Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth]

def table (A B C : Segment R) (x a b c : ℕ) :=
  let i := x+2+2+2
  let j := i+(A.size+1)
  let k := j+(B.size+1)
  (slot R i).seq ((slot R j).seq ((slot R k).seq ((body A a).seq
    ((body B b).seq (body C c)))))

theorem table_good (ha : A.Good) (hb : B.Good) (hc : C.Good) (x a b c : ℕ) :
    (table A B C x a b c).Good :=
  (slot_good _ _).seq ((slot_good _ _).seq ((slot_good _ _).seq
    ((body_good ha _).seq ((body_good hb _).seq (body_good hc _)))))

theorem dispatch {x a b c : ℕ} (h : At Q x ((table A B C x a b c).code x)) :
    Reach Q x a A ∧ Reach Q (x+2) b B ∧ Reach Q (x+2+2) c C := by
  unfold table at h
  obtain ⟨s₁,h₁⟩ := Segment.split h
  obtain ⟨s₂,h₂⟩ := Segment.split h₁
  obtain ⟨s₃,h₃⟩ := Segment.split h₂
  obtain ⟨a,h₄⟩ := Segment.split h₃
  obtain ⟨b,c⟩ := Segment.split h₄
  exact ⟨reach s₁ a,reach s₂ b,reach s₃ c⟩

def drive (L : Layout r R) (P : Program .standard r) (A B C : Segment R)
    (a b c : ℕ) : Segment R where
  size := 2*P.length + (table A B C 0 0 0 0).size
  code pc :=
    let x := loc pc P.length
    let ret := pc+(2*P.length+(table A B C 0 0 0 0).size)
    compile L pc ret P ++ (table A B C x (loc pc a) (loc pc b) (loc pc c)).code x
  length pc := by rw [List.length_append,Link.length,Segment.length]; rfl

theorem good (hp : Fixed P) (ha : A.Good) (hb : B.Good) (hc : C.Good) (a b c : ℕ) :
    (drive L P A B C a b c).Good := by
  intro pc
  apply Fixed.append
  · exact ⟨Link.randFree L _ _ hp.1,Link.noWidth L _ _ hp.2⟩
  · exact table_good ha hb hc _ _ _ _ _

structure Placed (Q : Program .standard R) (pc : ℕ) (L : Layout r R)
    (P : Program .standard r) (A B C : Segment R) (a b c : ℕ) : Prop where
  header : Linked L pc (pc+(drive L P A B C a b c).size) P Q
  one : Reach Q (loc pc P.length) (loc pc a) A
  two : Reach Q (loc pc (P.length+1)) (loc pc b) B
  three : Reach Q (loc pc (P.length+2)) (loc pc c) C

theorem place {a b c : ℕ} (h : At Q pc ((drive L P A B C a b c).code pc)) :
    Placed Q pc L P A B C a b c := by
  let x := loc pc P.length
  let ret := pc+(drive L P A B C a b c).size
  have a₀ : At Q pc (compile L pc ret P ++
      (table A B C x (loc pc a) (loc pc b) (loc pc c)).code x) := h
  have rest := a₀.right
  rw [Link.length] at rest
  obtain ⟨a₁,a₂,a₃⟩ := dispatch (x := x) rest
  exact ⟨a₀.left.linked,a₁,by rw [Link.loc_succ]; exact a₂,by
    rw [show P.length+2 = P.length+1+1 from rfl,Link.loc_succ,Link.loc_succ]; exact a₃⟩

end DFVS.Flat.LinkPorts
