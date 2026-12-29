import Copy
import Slots

/-!
# A fixed descending mixed-radix counter

The immutable words hold the largest legal digit at each position.
The mutable words contain the current tuple. Neither the number of
tuples nor the number of loop iterations is an operand of the program.
-/
namespace DFVS.Flat.Mixed

/-- All suffixes, with the first digit ranging down from `t` to zero. -/
def rows (L : List (List ℕ)) (t : ℕ) :=
  (List.range (t+1)).reverse.flatMap fun x => L.map (x :: ·)

def vectors : List ℕ → List (List ℕ)
  | [] => [[]]
  | m :: R => rows (vectors R) m

theorem rows_zero (L : List (List ℕ)) : rows L 0 = L.map (0 :: ·) := by
  simp [rows]

theorem rows_succ (L : List (List ℕ)) (t : ℕ) :
    rows L (t+1) = L.map ((t+1) :: ·) ++ rows L t := by
  rw [rows,List.range_succ,List.reverse_append]
  rfl

theorem length_rows (L : List (List ℕ)) (t : ℕ) :
    (rows L t).length = (t+1)*L.length := by
  simp [rows,List.length_flatMap]

theorem length_pos (R : List ℕ) : 0 < (vectors R).length := by
  induction R with
  | nil => exact Nat.zero_lt_one
  | cons m R ih => rw [vectors,length_rows]; exact Nat.mul_pos (Nat.succ_pos _) ih

theorem vectors_append (L R : List ℕ) :
    vectors (L++R) = (vectors L).flatMap (fun x => (vectors R).map (x ++ ·)) := by
  induction L with
  | nil => simp [vectors]
  | cons m L ih =>
    simp only [List.cons_append,vectors,rows,ih,List.map_flatMap,List.flatMap_assoc,
      List.flatMap_map,List.map_map,Function.comp_def]

/-- Time until the last carry has restored all digits, excluding the
final comparison and halt. -/
def ticks : List ℕ → ℕ
  | [] => 1
  | m :: R => (m+1)*(ticks R+7)+1

def cost (R : List ℕ) := 6*R.length+2 + (ticks R + 2)

theorem ticks_le (R : List ℕ) : ticks R ≤ (8*R.length+1)*(vectors R).length := by
  induction R with
  | nil => exact le_rfl
  | cons m R ih =>
    have hp := length_pos R
    have h : ticks R + 7 + 1 ≤ (8*(R.length+1)+1)*(vectors R).length := by
      rw [show 8*(R.length+1)+1 = (8*R.length+1)+8 by omega,add_mul]
      omega
    rw [ticks,vectors,length_rows,List.length_cons,mul_left_comm (8*(R.length+1)+1)]
    have hs := Nat.mul_le_mul_left (m+1) h
    rw [mul_add (m+1) (ticks R + 7)] at hs
    omega

theorem cost_le (R : List ℕ) : cost R ≤ (14*R.length+5)*(vectors R).length := by
  have ht := ticks_le R
  have hp := Nat.le_mul_of_pos_right (6*R.length+4) (length_pos R)
  rw [cost,show 14*R.length+5 = (6*R.length+4)+(8*R.length+1) by omega,add_mul]
  omega

open Cslib.WordRAM
open Relation.RelatesInSteps
open Induce (Mem)
open Slots (Words)

-- Registers 2 and 3 delimit the mutable row. Subtracting register 4
-- from a mutable address locates the corresponding maximum.
def program : Program .standard 7 := [
  .op (.copy 5 3), .branch (.eq 5 2) 12,
  .op (.bin .sub 5 5 1), .op (.load 6 5),
  .branch (.eq 6 0) 8, .op (.bin .sub 6 6 1),
  .op (.store 5 6), .jump 0,
  .op (.bin .sub 6 5 4), .op (.load 6 6),
  .op (.store 5 6), .jump 1, .halt 1]

theorem fixed : program.length = 13 ∧ program.IsRandFree ∧ ¬program.ReadsWidth := by
  refine ⟨rfl,?_⟩
  simp [program,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,
    Op.ReadsWidth,Op.bin]

def regs (M : Mem) (d e δ j x : ℕ) : Data 7 := ⟨![0,1,d,e,δ,j,x],M⟩
def atPC (p : ℕ) (M : Mem) (d e δ j x : ℕ) : State 7 := ⟨p,regs M d e δ j x⟩

variable {w i d e δ j x m t : ℕ} {M N : Mem} {P R : List ℕ}

private theorem set5 (v : ℕ) :
    (regs M d e δ j x).set 5 v = regs M d e δ v x := by
  apply Data.ext
  · funext r; fin_cases r <;> rfl
  rfl

private theorem set6 (v : ℕ) :
    (regs M d e δ j x).set 6 v = regs M d e δ j v := by
  apply Data.ext
  · funext r; fin_cases r <;> rfl
  rfl

theorem present : Next w program (atPC 0 M d e δ j x) (atPC 1 M d e δ e x) := by
  unfold Next
  refine step_op (o := .copy 5 3) rfl ?_
  exact congrArg some (set5 _)

theorem inspect (lo : d ≤ j) (hf : Fits w j) (hk : M j = t) :
    Runs w program (atPC 1 M d e δ (j+1) x) (atPC 4 M d e δ j t) 3 := by
  refine head _ (atPC 2 M d e δ (j+1) x) _ _ ?_ ?_
  · unfold Next
    rw [step_branch (s := atPC 1 M d e δ (j+1) x) (c := .eq 5 2) (t := 12) rfl,
      if_neg (show ¬ (Cond.eq 5 2).Holds (atPC 1 M d e δ (j+1) x).data from
        show j+1 ≠ d by omega)]
    rfl
  refine head _ (atPC 3 M d e δ j x) _ _ ?_ ?_
  · unfold Next
    refine step_op (o := .bin .sub 5 5 1) rfl ?_
    change (regs M d e δ (j+1) x).put w 5 (j+1-1) = _
    rw [Nat.add_sub_cancel,Data.put_of_fits hf,set5]
  refine head _ _ _ _ ?_ (.refl _)
  unfold Next
  refine step_op (o := .load 6 5) rfl ?_
  exact congrArg some ((set6 _).trans (congrArg (regs M d e δ j) hk))

theorem lower (lo : d ≤ j) (hf : Fits w j) (hk : M j = t+1) (ht : Fits w t) :
    Runs w program (atPC 1 M d e δ (j+1) x)
      (atPC 0 (Function.update M j t) d e δ j t) 7 := by
  refine (inspect lo hf hk).trans (m := 4) ?_
  refine head _ (atPC 5 M d e δ j (t+1)) _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .eq 6 0) (t := 8) rfl,if_neg
      (show ¬(Cond.eq 6 0).Holds (atPC 4 M d e δ j (t+1)).data from Nat.succ_ne_zero t)]
    rfl
  refine head _ (atPC 6 M d e δ j t) _ _ ?_ ?_
  · unfold Next
    refine step_op (o := .bin .sub 6 6 1) rfl ?_
    change (regs M d e δ j (t+1)).put w 6 (t+1-1) = _
    rw [Nat.add_sub_cancel,Data.put_of_fits ht,set6]
  refine head _ (atPC 7 (Function.update M j t) d e δ j t) _ _ ?_ ?_
  · exact step_op (o := .store 5 6) rfl rfl
  exact .single (step_jump (t := 0) rfl)

theorem carry (lo : d ≤ j) (hf : Fits w j) (hk : M j = 0) (hr : M (j-δ) = m) :
    Runs w program (atPC 1 M d e δ (j+1) x)
      (atPC 1 (Function.update M j m) d e δ j m) 8 := by
  refine (inspect lo hf hk).trans (m := 5) ?_
  refine head _ (atPC 8 M d e δ j 0) _ _ ?_ ?_
  · unfold Next
    rw [step_branch (c := .eq 6 0) (t := 8) rfl,if_pos
      (show (Cond.eq 6 0).Holds (atPC 4 M d e δ j 0).data from rfl)]
    rfl
  refine head _ (atPC 9 M d e δ j (j-δ)) _ _ ?_ ?_
  · unfold Next
    refine step_op (o := .bin .sub 6 5 4) rfl ?_
    change (regs M d e δ j 0).put w 6 (j-δ) = _
    rw [Data.put_of_fits (hf.of_le (Nat.sub_le _ _)),set6]
  refine head _ (atPC 10 M d e δ j m) _ _ ?_ ?_
  · unfold Next
    refine step_op (o := .load 6 6) rfl ?_
    exact congrArg some ((set6 _).trans (congrArg (regs M d e δ j) hr))
  refine head _ (atPC 11 (Function.update M j m) d e δ j m) _ _ ?_ ?_
  · exact step_op (o := .store 5 6) rfl rfl
  exact .single (step_jump (t := 1) rfl)

/-- Each execution of instruction zero exposes the mutable row. All
other transitions between observations are digit changes or carries. -/
inductive Walk (w d e δ : ℕ) : State 7 → State 7 → List (List ℕ) → ℕ → Prop where
  | visit {M : Mem} {j x : ℕ} {ys : List ℕ} (len : d+ys.length = e)
      (held : Block.HoldsList d ys M) :
      Walk w d e δ (atPC 0 M d e δ j x) (atPC 1 M d e δ e x) [ys] 1
  | dec {M : Mem} {j x t : ℕ} (lo : d ≤ j) (hi : j < e)
      (hf : Fits w j) (hk : M j = t+1) (ht : Fits w t) :
      Walk w d e δ (atPC 1 M d e δ (j+1) x)
        (atPC 0 (Function.update M j t) d e δ j t) [] 7
  | roll {M : Mem} {j x m : ℕ} (lo : d ≤ j) (hi : j < e) (sep : j-δ < d)
      (hf : Fits w j) (hk : M j = 0) (hr : M (j-δ) = m) :
      Walk w d e δ (atPC 1 M d e δ (j+1) x)
        (atPC 1 (Function.update M j m) d e δ j m) [] 8
  | seq {s t u : State 7} {l r : List (List ℕ)} {a b : ℕ}
      (left : Walk w d e δ s t l a) (right : Walk w d e δ t u r b) :
      Walk w d e δ s u (l++r) (a+b)

theorem Walk.runs {s u : State 7} {L : List (List ℕ)} (h : Walk w d e δ s u L t) :
    Runs w program s u t := by
  induction h with
  | visit => exact .single present
  | dec lo _ hf hk ht => exact lower lo hf hk ht
  | roll lo _ _ hf hk hr => exact carry lo hf hk hr
  | seq _ _ hl hr => exact hl.trans hr

private theorem extend (t : ℕ) :
    ((vectors R).map ((P++[t]) ++ ·)) = ((vectors R).map (t :: ·)).map (P ++ ·) := by
  simp only [List.map_map,Function.comp_def,List.append_assoc,List.singleton_append]

/-- Enumerate an entire suffix. Its first cell is restored even on the
final carry, and the prefix never changes during the suffix walk. -/
theorem loop (hm : Words w M) (lo : δ ≤ d) (sep : j-δ+R.length ≤ d)
    (len : j+R.length = e) (pos : d+P.length = j) (he : Fits w e)
    (hr : Block.HoldsList (j-δ) R M) (hp : Block.HoldsList d P M)
    (hd : Block.HoldsList j R M) (cursor x : ℕ) :
    ∃ y, Walk w d e δ (atPC 0 M d e δ cursor x) (atPC 1 M d e δ j y)
      ((vectors R).map (P ++ ·)) (ticks R) := by
  induction R generalizing M P j cursor x with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst j
    simp only [vectors,List.map_cons,List.map_nil,List.append_nil,ticks]
    exact ⟨x,Walk.visit pos hp⟩
  | cons m R ih =>
    rw [List.length_cons] at sep len
    have hj : Fits w j := he.of_le (by omega)
    have cons (t : ℕ) (M : Mem) (hm : Words w M)
        (hr : Block.HoldsList (j-δ) (m :: R) M) (hp : Block.HoldsList d P M)
        (hd : Block.HoldsList j (t :: R) M) (cursor x : ℕ) :
        Walk w d e δ (atPC 0 M d e δ cursor x)
          (atPC 1 (Function.update M j m) d e δ j m)
          ((rows (vectors R) t).map (P ++ ·)) ((t+1)*(ticks R+7)+1) := by
      induction t generalizing M cursor x
      all_goals
        obtain ⟨hdig,hd'⟩ := Block.holdsList_cons_iff.mp hd
        obtain ⟨hmax,hr'⟩ := Block.holdsList_cons_iff.mp hr
        rw [show j-δ+1 = j+1-δ by omega] at hr'
        have part := hp.append (Block.holdsList_cons_iff.mpr ⟨pos.symm ▸ hdig,
          Block.holdsList_nil _ _⟩)
        obtain ⟨y,first⟩ := ih (P := P++[_]) hm (by omega) (by omega)
          (by rw [List.length_append,List.length_singleton]; omega) hr' part hd' cursor x
        rw [extend] at first
      case zero =>
        have a := first.seq (Walk.roll (by omega) (by omega) (by omega) hj hdig hmax)
        simpa only [rows_zero,List.append_nil,zero_add,one_mul,Nat.add_assoc] using a
      case succ t it =>
        let U := Function.update M j t
        have ft : Fits w t := (hm j).of_le (by omega)
        have wu : Words w U := by
          intro z
          by_cases hz : z = j
          · subst z; simpa [U] using ft
          · rw [show U z = M z from Function.update_of_ne hz _ _]; exact hm z
        have ru : Block.HoldsList (j-δ) (m::R) U :=
          hr.frame (fun z _ r => Function.update_of_ne (by rw [List.length_cons] at r; omega) _ _)
        have pu : Block.HoldsList d P U :=
          hp.frame (fun z _ r => Function.update_of_ne (by omega) _ _)
        have du : Block.HoldsList j (t::R) U :=
          Block.holdsList_cons_iff.mpr ⟨Function.update_self ..,
            hd'.frame (fun z l _ => Function.update_of_ne (by omega) _ _)⟩
        have tail := it U wu ru pu du j t
        rw [show Function.update U j m = Function.update M j m by
          simp [U,Function.update_idem]] at tail
        have a := (first.seq (Walk.dec (by omega) (by omega) hj hdig ft)).seq tail
        rw [rows_succ,List.map_append,show (t+1+1)*(ticks R+7)+1 =
          ticks R + 7 + ((t+1)*(ticks R+7)+1) by rw [Nat.succ_mul]; omega]
        simpa only [List.append_nil] using a
    have heq : Function.update M j m = M := by
      exact (congrArg (Function.update M j) (Block.holdsList_cons_iff.mp hd).1.symm).trans
        (Function.update_eq_self ..)
    have result := cons m M hm hr hp hd cursor x
    rw [heq] at result
    exact ⟨m,result⟩

def entry (M : Mem) (i d n : ℕ) := atPC 0 M d (d+n) (d-i) d 0

theorem bounded (hm : Words w M) (ho : Fits w 1) {n : ℕ} (hf : Fits w (d+n))
    {s : State 7} (h : Runs w program (entry M i d n) s t) : s.data.Bounded w := by
  apply h.bounded
  have hd := hf.of_le (Nat.le_add_right d n)
  have hi := hd.of_le (Nat.sub_le d i)
  refine ⟨?_,hm⟩
  intro r
  fin_cases r <;> first | exact fits_zero w | exact ho | exact hd | exact hf | exact hi

theorem finish : Next w program (atPC 1 M d e δ d x) (atPC 12 M d e δ d x) ∧
    step w program (atPC 12 M d e δ d x) = .halt 1 := by
  constructor
  · unfold Next
    rw [step_branch (c := .eq 5 2) (t := 12) rfl,if_pos
      (show (Cond.eq 5 2).Holds (atPC 1 M d e δ d x).data from rfl)]
    rfl
  exact step_halt (s := atPC 12 M d e δ d x) (i := 1) rfl

/-- The initial copy is also the last memory of the counter. No clearing
or fresh-memory hypothesis is needed for the mutable row. -/
structure Built (w i d : ℕ) (M N : Mem) (R : List ℕ) : Prop where
  copied : Copy.Copied w M N i d R
  words : Words w N
  trace : ∃ y, Walk w d (d+R.length) (d-i) (entry N i d R.length)
    (atPC 1 N d (d+R.length) (d-i) d y) (vectors R) (ticks R)
  halt : run w program (ticks R+2) (entry N i d R.length) = some (1,ticks R+2)

theorem execute (hm : Words w M) (ho : Fits w 1) (hf : Fits w (d+R.length))
    (sep : i+R.length ≤ d) (hr : Block.HoldsList i R M) :
    ∃ N, Built w i d M N R := by
  obtain ⟨N,hc⟩ := Copy.copy hr (.inl sep) (hf.of_le (by omega)) hf
  have hn := hc.fits hm ho
  have he : d-(d-i) = i := by omega
  have h := loop (δ := d-i) (j := d) (P := []) hn (by omega) (by omega) rfl rfl hf
    (by rw [he]; exact hc.source) (Block.holdsList_nil _ _) hc.written.held d 0
  simp only [List.nil_append] at h
  rw [show (vectors R).map (fun x => x) = vectors R from List.map_id _] at h
  obtain ⟨y,walk⟩ := h
  have stop := finish (w := w) (M := N) (δ := d-i) (d := d) (e := d+R.length) (x := y)
  have go := walk.runs.trans (.single stop.1)
  exact ⟨N,hc,hn,⟨y,walk⟩,(Executes.of_runs go (Executes.halt stop.2)).run_eq⟩

end DFVS.Flat.Mixed
