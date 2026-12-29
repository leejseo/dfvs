import ShadeWrite
import ShadeRead

/-! # Receiving bounded labels in the graph worker -/
namespace DFVS.Flat.Shade
open Cslib.WordRAM
open Induce (Mem)
open Slots (Words WritesIn width)
variable {a : Config} {M N : Mem} {s q n : ℕ}

def config (q n i s j : ℕ) : Config := ⟨q,8*q+2*n,24*q+i*q,s,j⟩

def clip {s m : ℕ} (q : ℕ) (f : Fin s → Fin m) (j : Fin s) := min q (f j).val

def port (q : ℕ) (M : Mem) (i v : ℕ) : State 14 :=
  atPC (config q 0 0 0 0) 31 ⟨M,i,v,0,0,0⟩

inductive Feed (q : ℕ) (f : Fin s → ℕ) (M : Mem) : Mem → ℕ → Prop where
  | start : Feed q f M M 0
  | next {N : Mem} {i : ℕ} (prev : Feed q f M N i) (hi : i < s)
      (ready : (port q N (i+q) (f ⟨i,hi⟩)).data.Bounded (width q))
      (go : run (width q) program 2 (port q N (i+q) (f ⟨i,hi⟩)) = some (0,2)) :
      Feed q f M (Function.update N (i+q) (f ⟨i,hi⟩)) (i+1)

theorem feed (hq : 0 < q) (hm : Words (width q) M) (f : Fin s → ℕ) (hs : s ≤ q)
    (hf : ∀ j, f j ≤ q) (n : ℕ) (hn : n ≤ s) :
    ∃ N, Words (width q) N ∧ WritesIn M N q (2*q) ∧ Feed q f M N n ∧
      ∀ j : Fin s, j.val < n → N (j.val+q) = f j := by
  induction n with
  | zero => exact ⟨M,hm,fun _ _ => rfl,.start,by simp⟩
  | succ n ih =>
    obtain ⟨P,hp,fr,t,out⟩ := ih (by omega)
    let j : Fin s := ⟨n,hn⟩
    have bound := hf j
    have hw := WalkState.room hq
    have fv := hw.of_le (show f j ≤ 28*q by omega)
    have ok : (port q P (n+q) (f j)).data.Bounded (width q) := by
      refine ⟨?_,hp⟩
      intro r
      apply hw.of_le
      fin_cases r <;> simp [port,atPC,config,Bank.data] <;> omega
    have go : run (width q) program 2 (port q P (n+q) (f j)) = some (0,2) := by
      have op : Run (width q) (config q 0 0 0 0) 31 ⟨P,n+q,f j,0,0,0⟩ 32
          ⟨Function.update P (n+q) (f j),n+q,f j,0,0,0⟩ 1 :=
        save 2 3 _ _ rfl rfl rfl (.refl _)
      exact (Executes.of_runs op (.halt (step_halt (i:=0) rfl))).run_eq
    refine ⟨_,?_,fr.trans (fun i h => Function.update_of_ne (by omega) _ _),
      .next t hn ok go,?_⟩
    · intro i
      by_cases eq : i = n+q
      · rw [eq,Function.update_self]; exact fv
      · rw [Function.update_of_ne eq]; exact hp i
    · intro k hk
      by_cases e : k.val = n
      · have : k = j := Fin.ext e
        rw [this]; exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega)]; exact out k (by omega)

theorem range (hq : 0 < q) {i : ℕ} (hi : i ≤ q) :
    24*q+i*q+q ≤ 42*(q*q) := by
  have := Nat.mul_le_mul_right q hi
  have := Nat.le_mul_of_pos_left q hq
  omega

theorem equal {k j a m : ℕ} (f : Fin s → Fin m) (lo : 1 ≤ a) (hj : 1 ≤ j) (le : j ≤ q)
    (b : Bool) (i n : ℕ) :
    decide (value (config q n i s a) (clip q f) k b = j) =
    (b && if h : k < s then decide (a+(f ⟨k,h⟩).val = j) else false) := by
  cases b <;> simp [value,config,clip]
  · omega
  · by_cases h : k < s <;> simp [h] <;> omega

end DFVS.Flat.Shade
