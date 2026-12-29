import WalkISAJobs

/-! # Cost composition for graph commands -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open Slots (width Words)
open Indexed (Mask)
open Induce (Mem)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ}
  {q h b i a j k n p s t w : ℕ} {M N P : Mem} {X : Mask V} {u : Job} {L R : List Job}

def Batch (q h b : ℕ) (d : Indexed.Data V) (M N : Mem) (L : List Job) (t : ℕ) :=
  ∃ n, Steps q h b d M N L n ∧ n ≤ t

theorem Batch.skip : Batch q h b d M M [] n := ⟨0,.skip M,Nat.zero_le _⟩

theorem Batch.mono (g : Batch q h b d M N L t) (e : t ≤ n) :
    Batch q h b d M N L n := by
  obtain ⟨i,a,l⟩ := g
  exact ⟨i,a,l.trans e⟩

theorem Batch.step (g : Acts q h b d M N u n) :
    Batch q h b d M N [u] n := ⟨_,.step g,le_rfl⟩

theorem Batch.seq (l : Batch q h b d M P L t) (r : Batch q h b d P N R n) :
    Batch q h b d M N (L++R) (t+n) := by
  obtain ⟨a,x,hx⟩ := l
  obtain ⟨b,y,hy⟩ := r
  exact ⟨_,x.seq y,Nat.add_le_add hx hy⟩

theorem digits (hw : wide q h b ≤ w) (hp : p ≤ 2*h+b)
    (hj : RamTicket.Fits h b (j+1)) :
    GateMachine.bits q p j ≤ w := by
  have lt := (Nat.log2_lt (show j+1 ≠ 0 by omega)).2 hj
  unfold GateMachine.bits GateMachine.digits wide RamTicket.wordBits at *
  omega

def colors {m : ℕ} (f : Fin s → Fin m) (i : ℕ) : List Job :=
  (List.range i).map fun j =>
    { kind := .label, depth := j, size := if h : j < s then (f ⟨j,h⟩).val else 0 }

theorem feedAll {m : ℕ} {f : Fin s → Fin m}
    (hq : 0 < q) (hs : s ≤ q) (e : Shade.Feed q (Shade.clip q f) M N i) :
    Batch q h b d M N (colors f i) (5*i) := by
  induction e with
  | start => exact Batch.skip
  | @next P j _ hj _ _ ih =>
    have a : Acts q h b d P (Function.update P (j+q) (Shade.clip q f ⟨j,hj⟩))
        { kind := .label, depth := j, size := (f ⟨j,hj⟩).val } 5 := by
      intro w y hw _ m g
      subst P
      obtain ⟨z,n,r,eq,l⟩ := feed_run (i:=j) (j:=(f ⟨j,hj⟩).val)
        g.volume g.depth g.size (((WalkState.room hq).mono (narrow hw)).of_le (by omega))
      exact ⟨z,n,r,eq,by omega⟩
    simpa [colors,List.range_succ,hj,Nat.mul_succ] using ih.seq (Batch.step a)

end DFVS.Flat.WalkISA
