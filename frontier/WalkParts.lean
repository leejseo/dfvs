import WalkISAJobs

/-! # Splitting a derivation at any command boundary -/
namespace DFVS.Flat.WalkISA
open Induce (Mem)
variable {V : Type} {d : Indexed.Data V} {q h b n k : ℕ} {M N P : Mem}
    {u : Job} {A B : List Job}

inductive Line (q h b : ℕ) (d : Indexed.Data V) : Mem → Mem → List Job → ℕ → Prop where
  | nil (M : Mem) : Line q h b d M M [] 0
  | cons {M N P : Mem} {u : Job} {L : List Job} {n t : ℕ}
      (a : Acts q h b d M P u n) (l : Line q h b d P N L t) :
      Line q h b d M N (u::L) (n+t)

theorem Line.append (a : Line q h b d M P A n) (l : Line q h b d P N B k) :
    Line q h b d M N (A++B) (n+k) := by
  induction a with
  | nil => simpa using l
  | cons f _ ih => simpa only [List.cons_append,Nat.add_assoc] using Line.cons f (ih l)

theorem Steps.line (s : Steps q h b d M N A n) : Line q h b d M N A n := by
  induction s with
  | skip => exact .nil _
  | step f => exact .cons f (.nil _)
  | seq _ _ ih jh => exact ih.append jh

theorem Line.steps (s : Line q h b d M N A n) : Steps q h b d M N A n := by
  induction s with
  | nil => exact .skip _
  | cons f _ ih => exact (Steps.step f).seq ih
theorem Steps.empty (s : Steps q h b d M N [] n) : M = N ∧ n = 0 := by
  cases s.line
  exact ⟨rfl,rfl⟩

theorem Steps.single (s : Steps q h b d M N [u] n) : Acts q h b d M N u n := by
  cases s.line with
  | cons f l => cases l; exact f

theorem Steps.parts (s : Steps q h b d M N (A++B) n) :
    ∃ P a b₀, Steps q h b d M P A a ∧ Steps q h b d P N B b₀ ∧ n = a+b₀ := by
  induction A generalizing M n with
  | nil => exact ⟨M,0,n,.skip M,s,(Nat.zero_add _).symm⟩
  | cons u A ih =>
    cases s.line with
    | cons f l =>
      obtain ⟨P,a,b₀,left,right,eq⟩ := ih l.steps
      exact ⟨P,_,b₀,(Steps.step f).seq left,right,by omega⟩

end DFVS.Flat.WalkISA
