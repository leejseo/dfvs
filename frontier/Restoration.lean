import Guesses
import Isolate
import Replies

/-!
# Restoration in a single data memory

Extract the live keys once and save all the graphs once. Every budget
uses this read-only archive. The two result banks alternate on the
way back. The subset loop restores its zero bank after the final carry.
A successful compression copies the stored mask from bank 5q. The control of the trial loop is charged separately.
-/
namespace DFVS.Flat.Restoration
open Cslib.WordRAM
open Induce (Mem Marks)
open Indexed (Mask Code oracleFree)
open Slots (Reply BankAt GraphAt Words Keep WritesIn width)

variable {V : Type} {d : Indexed.Data V} {W X : Mask V} {v : V}
  {L : List V} {key : V → ℕ} {q j k h p b i a u w : ℕ} {M N T : Mem}

abbrev Result (V : Type) := Option (Mask V) × ℕ
abbrev Frames (V : Type) := List (Indexed.Data V × V)

section Costs
variable [DecidableEq V] [Fintype V]

def flag (d : Indexed.Data V) (X : Mask V) (v : V) (j : ℕ) :=
  if Reinsert.size d X v ≤ j then 1 else 0

def continuation (d : Indexed.Data V) (X : Mask V) (v : V) (j : ℕ) :=
  Reinsert.resume oracleFree d (Reinsert.enlarged d X v) j (flag d X v j)

def deliverTime (d : Indexed.Data V) := 9*d.vs.length+2

def insert (d : Indexed.Data V) (X : Mask V) (v : V) (j : ℕ) : Result V :=
  let a := continuation d X v j
  (a.val, Reinsert.insertTime d X v + 40*a.time + deliverTime d)

theorem insert_eq (d : Indexed.Data V) (X : Mask V) (v : V) (j : ℕ) :
    (insert d X v j).1 = (d.restoreOne oracleFree j v X).val ∧
    (insert d X v j).2 ≤ 40*(d.restoreOne oracleFree j v X).time := by
  have hl : Reinsert.size d X v ≤ d.vs.length := by
    rw [Reinsert.size,Indexed.Data.val_card]
    exact List.length_filter_le _ _
  simp only [insert,continuation,Reinsert.resume,flag,deliverTime,Reinsert.insertTime,Reinsert.size,
    Reinsert.enlarged,Indexed.Data.restoreOne,Code.time_bind,Code.val_bind,
    Indexed.Data.time_materialize,Indexed.Data.time_card] at *
  by_cases hh : (d.card (d.materialize (Indexed.cup (Indexed.single v) X)).val).val ≤ j <;>
    simp only [hh,↓reduceIte,Nat.zero_ne_one] <;> exact ⟨trivial,by omega⟩

def unwind (j : ℕ) : Frames V → Result V
  | [] => (some Indexed.zero,1)
  | (g,v) :: F =>
    let z := unwind j F
    let a := match z.1 with
      | none => (none,1)
      | some X => insert g X v j
    (a.1,z.2+a.2+2)

def trials (F : Frames V) : ℕ → Result V
  | 0 => unwind 0 F
  | j+1 =>
    let a := trials F j
    match a.1 with
    | none =>
      let y := unwind (j+1) F
      (y.1,a.2+y.2+1)
    | some X => (some X,a.2+2)

theorem unwind_eq (F : Frames V) (j : ℕ) :
    (unwind j F).1 = (Isolate.unwind oracleFree j F).1 ∧
    (unwind j F).2 ≤ 40*(Isolate.unwind oracleFree j F).2 := by
  induction F with
  | nil => exact ⟨rfl,show 1 ≤ 40*1 by decide⟩
  | cons e F ih =>
    rcases e with ⟨g,v⟩
    rw [unwind,Isolate.unwind]
    simp only [ih.1]
    have h := ih.2
    cases (Isolate.unwind oracleFree j F).1 with
    | none => exact ⟨rfl,by simp; omega⟩
    | some X =>
      have hc := (insert_eq g X v j).2
      exact ⟨(insert_eq g X v j).1,by dsimp; omega⟩

/-- Copy the initial arc array to slot zero and write its end pointer.
When the list is empty the descent stops without reading a slot. -/
def seedTime (d : Indexed.Data V) (L : List V) :=
  if L.isEmpty then 0 else 12*d.es.length+4

def archiveTime (d : Indexed.Data V) (L : List V) :=
  seedTime d L + Isolate.cost d L

omit [Fintype V] in
theorem archive_le (d : Indexed.Data V) (L : List V) :
    archiveTime d L ≤ 12*Isolate.indexed d L + 2 := by
  have h : seedTime d L ≤ 6*Isolate.indexed d L := by
    cases L with
    | nil => exact Nat.zero_le _
    | cons v L => simp [seedTime,Isolate.indexed]; omega
  have := Isolate.cost_le d L
  unfold archiveTime
  omega

theorem unwind_budget (d : Indexed.Data V) (L : List V) (j : ℕ) :
    archiveTime d L + (unwind j (Isolate.frames d L)).2 ≤
      42*(d.restoreList oracleFree j L).time := by
  rw [(Isolate.restore_eq d oracleFree j L).2]
  have pos : 0 < (Isolate.unwind oracleFree j (Isolate.frames d L)).2 := by
    cases Isolate.frames d L with
    | nil => exact Nat.zero_lt_one
    | cons e l => rcases e with ⟨g,v⟩; rw [Isolate.unwind]; exact Nat.succ_pos _
  have := archive_le d L
  have := (unwind_eq (Isolate.frames d L) j).2
  omega

theorem trials_eq (d : Indexed.Data V) (L : List V) (k : ℕ) :
    (trials (Isolate.frames d L) k).1 = (d.tryBudgets oracleFree L k).val ∧
    archiveTime d L + (trials (Isolate.frames d L) k).2 ≤
      42*(d.tryBudgets oracleFree L k).time := by
  have eq (j : ℕ) : (unwind j (Isolate.frames d L)).1 =
      (d.restoreList oracleFree j L).val :=
    (unwind_eq _ j).1.trans (Isolate.restore_eq d oracleFree j L).1.symm
  induction k with
  | zero => exact ⟨eq 0,unwind_budget _ _ _⟩
  | succ j ih =>
    rw [trials,Indexed.Data.tryBudgets,Code.time_bind,Code.val_bind]
    simp only [← ih.1]
    have ht := ih.2
    cases (trials (Isolate.frames d L) j).1 with
    | none =>
      have := unwind_budget d L (j+1)
      exact ⟨eq _,by dsimp; omega⟩
    | some X => exact ⟨rfl,by simp only [Code.time_pure]; omega⟩

def result (d : Indexed.Data V) (W : Mask V) (k : ℕ) : Result V :=
  trials (Isolate.frames d (d.list W).val) k

def charge (d : Indexed.Data V) (W : Mask V) (k : ℕ) :=
  (5*d.vs.length+2) + Reinsert.listTime d W + archiveTime d (d.list W).val +
    (result d W k).2 + (9*d.vs.length+2) + 1

theorem result_eq (d : Indexed.Data V) (W : Mask V) (k : ℕ) :
    (result d W k).1 = (d.restore oracleFree W k).val :=
  (trials_eq d _ k).1

theorem charge_le (d : Indexed.Data V) (W : Mask V) (k : ℕ) :
    charge d W k ≤ 42*(d.restore oracleFree W k).time := by
  have h := (trials_eq d (d.list W).val k).2
  have hl : (d.list W).val.length ≤ d.vs.length := by
    rw [Indexed.Data.val_list]; exact List.length_filter_le _ _
  rw [charge,result,Reinsert.listTime,Indexed.Data.restore,Code.time_bind,Indexed.Data.time_list]
  omega

end Costs

/-! ## Reusable zero mask -/

def clearProgram : Program .standard 5 := [
  .branch (.eq 2 3) 5, .op (.load 4 2), .op (.store 4 0),
  .op (.bin .add 2 2 1), .jump 0, .halt 0]

private def clearing (M : Mem) (i e x : ℕ) : Data 5 := ⟨![0,2,i,e,x],M⟩

def cleared (M : Mem) (q : ℕ) (d : Indexed.Data V) :=
  clearing M (8*q) (8*q+2*d.vs.length) 0

private theorem firstKey {e x : ℕ} (hi : i+2 ≤ e) (hw : Fits w e) (hu : M i = u) :
    Runs w clearProgram ⟨0,clearing M i e x⟩
      ⟨0,clearing (Function.update M u 0) (i+2) e u⟩ 5 := by
  let m := Function.update M u 0
  have h1 : Next w clearProgram ⟨0,clearing M i e x⟩ ⟨1,clearing M i e x⟩ := by
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 5) (by rfl),if_neg (by change i ≠ e; omega)]
  have h2 : Next w clearProgram ⟨1,clearing M i e x⟩ ⟨2,clearing M i e u⟩ := by
    refine step_op (s := ⟨1,clearing M i e x⟩) (o := .load 4 2) rfl ?_
    rw [Op.eval_load,← hu]
    apply congrArg some
    apply Data.ext
    · funext r; fin_cases r <;> rfl
    · rfl
  have h3 : Next w clearProgram ⟨2,clearing M i e u⟩ ⟨3,clearing m i e u⟩ :=
    step_op (s := ⟨2,clearing M i e u⟩) (o := .store 4 0) rfl rfl
  have h4 : Next w clearProgram ⟨3,clearing m i e u⟩ ⟨4,clearing m (i+2) e u⟩ := by
    refine step_op (s := ⟨3,clearing m i e u⟩) (o := .bin .add 2 2 1) rfl ?_
    change (clearing m i e u).put w 2 (i+2) = _
    rw [Data.put_of_fits (hw.of_le hi)]
    apply congrArg some
    apply Data.ext
    · funext r; fin_cases r <;> rfl
    · rfl
  have h5 : Next w clearProgram ⟨4,clearing m (i+2) e u⟩ ⟨0,clearing m (i+2) e u⟩ :=
    step_jump (s := ⟨4,clearing m (i+2) e u⟩) rfl
  exact .tail _ _ _ _ (.tail _ _ _ _ (.tail _ _ _ _ (.tail _ _ _ _ (.single h1) h2) h3) h4) h5

private theorem clearLoop {e x : ℕ} (vs : List V) (hn : Keys.Names key q) (lo : q ≤ i)
    (he : i+2*vs.length = e) (hw : Fits w e)
    (hg : Block.HoldsList i (Induce.words key (Induce.diag vs)) M) :
    ∃ N y, Runs w clearProgram ⟨0,clearing M i e x⟩ ⟨5,clearing N e e y⟩ (5*vs.length+1) ∧
      (∀ v ∈ vs, N (key v) = 0) ∧ (∀ r, N r = 0 ∨ N r = M r) ∧ WritesIn M N 0 q := by
  induction vs generalizing M i x with
  | nil =>
    have : i = e := by simpa using he
    subst i
    refine ⟨M,x,.single ?_,by simp,fun _ => .inr rfl,fun _ _ => rfl⟩
    unfold Next
    rw [step_branch (c := .eq 2 3) (t := 5) (by rfl),if_pos (by rfl)]
  | cons v vs ih =>
    rw [List.length_cons,Nat.mul_succ] at he
    obtain ⟨hv,_,tail⟩ :=
      (Block.holdsList_cons_iff.mp hg).imp_right Block.holdsList_cons_iff.mp
    have step := firstKey (x := x) (by omega : i+2 ≤ e) hw hv
    let T := Function.update M (key v) 0
    have hh := hn.lt v
    have away (r : ℕ) (hr : q ≤ r) : T r = M r :=
      Function.update_of_ne (by omega) _ _
    obtain ⟨N,y,rest,z,h,bk⟩ := ih (M := T) (i := i+2) (x := key v)
      (by omega) (by omega) (tail.frame fun r lo _ => away r (by omega))
    refine ⟨N,y,?_,?_,?_,fun r hr => (bk r hr).trans (away _ (by omega))⟩
    · rw [List.length_cons,Nat.mul_succ,show 5*vs.length+5+1 = 5+(5*vs.length+1) by omega]
      exact step.trans rest
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | he
      · exact (h _).elim id (fun ht => ht.trans (Function.update_self ..))
      · exact z u he
    · intro r
      rcases h r with ha | ha
      · exact .inl ha
      by_cases hr : r = key v
      · subst r; exact .inl (ha.trans (Function.update_self ..))
      · exact .inr (ha.trans (Function.update_of_ne hr _ _))

structure Cleared (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) : Prop where
  zero : BankAt N key Indexed.zero 0
  frame : WritesIn M N 0 q
  words : Words (width q) N
  trace : ∃ y, Runs (width q) clearProgram ⟨0,cleared M q d⟩ ⟨5,y⟩
    (5*d.vs.length+1) ∧ y.mem = N ∧ step (width q) clearProgram ⟨5,y⟩ = .halt 0

theorem clear (hd : d.Valid) (hn : Keys.Names key q) (hg : GraphAt M key d (8*q))
    (hm : Words (width q) M) (hw : Fits (width q) (8*q+2*d.vs.length)) :
    ∃ N, Cleared q M N key d := by
  obtain ⟨N,y,go,hz,vals,fr⟩ := clearLoop (x := 0) d.vs hn (by omega : q ≤ 8*q) rfl hw hg.diagonal
  refine ⟨N,fun v => hz v (hd.verts.all v),fr,?_,_,go,rfl,?_⟩
  · intro r
    rcases vals r with h|h
    · rw [h]; exact fits_zero _
    · rw [h]; exact hm r
  · exact step_halt (s := ⟨5,clearing N _ _ y⟩) (i := 0) rfl

theorem Cleared.halt (h : Cleared q M N key d) :
    run (width q) clearProgram (5*d.vs.length+2) ⟨0,cleared M q d⟩ =
      some (0,5*d.vs.length+2) := by
  obtain ⟨y,go,_,endp⟩ := h.trace
  exact (Executes.of_runs go (Executes.halt endp)).run_eq

theorem clear_bounded {s : State 5} (hm : Words (width q) M) (hv : d.vol ≤ q)
    (hr : Runs (width q) clearProgram ⟨0,cleared M q d⟩ s i) : s.data.Bounded (width q) := by
  unfold Indexed.Data.vol at hv
  have hs := Slots.room (q := q) (i := 0) (by omega) (by omega)
  unfold Slots.stride at hs
  apply hr.bounded
  refine ⟨?_,hm⟩
  intro r
  fin_cases r <;> apply hs.of_le <;> simp [cleared,clearing] <;> omega


/-! ## A private archive beyond the saved recursive calls -/

def base (q : ℕ) := 43*(q*q)

private theorem large (hq : 0 < q) : 14*q ≤ base q := by
  have : q ≤ q*q := Nat.le_mul_of_pos_left q hq
  unfold base
  omega

private theorem fit (hq : 0 < q) : Fits (width q) (14*q) :=
  (Slots.room hq (i := 0) (by omega)).of_le (Nat.le_add_right _ _)

def header : Program .standard 2 := [.op (.store 0 1),.halt 1]
def headData (M : Mem) (b z : ℕ) : Data 2 := ⟨![b,z],M⟩

structure Head (w : ℕ) (M N : Mem) (b z : ℕ) : Prop where
  step : Next w header ⟨0,headData M b z⟩ ⟨1,headData N b z⟩
  halt : Cslib.WordRAM.step w header ⟨1,headData N b z⟩ = .halt z
  write : N b = z
  frame : ∀ i, i ≠ b → N i = M i

theorem make_header (M : Mem) (w b z : ℕ) : Head w M (Function.update M b z) b z :=
  ⟨step_op (s := ⟨0,headData M b z⟩) (o := .store 0 1) rfl rfl,
    step_halt (s := ⟨1,headData _ b z⟩) (i := 1) rfl,Function.update_self ..,
    fun _ h => Function.update_of_ne h _ _⟩

/-- A frame is recovered by its depth, both in the extracted key list
and in the fixed-stride archive. Its vertex array is shared. -/
structure Location (q : ℕ) (M : Mem) (key : V → ℕ) (i : ℕ)
    (g : Indexed.Data V) (v : V) : Prop where
  valid : g.Valid
  vol : g.vol ≤ q
  pivot : M (10*q+i) = key v
  diagonal : Block.HoldsList (8*q) (Induce.vertices key g) M
  arcs : Block.HoldsList (base q+i*Isolate.stride q)
    (Isolate.slot key g (base q+i*Isolate.stride q)) M

theorem Location.source (hl : Location q M key i d v) (hm : Words (width q) M) :
    WorkTransfer.Source q (base q+i*Isolate.stride q+1) M key d := by
  have hq : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos _) hl.vol
  have := large hq
  obtain ⟨header,arcs⟩ := Block.holdsList_cons_iff.mp hl.arcs
  refine ⟨hl.diagonal,arcs,by omega,?_⟩
  rw [← header]
  exact hm _

def Located (q : ℕ) (M : Mem) (key : V → ℕ) (i : ℕ) (F : Frames V) : Prop :=
  ∀ j g v, F[j]? = some (g,v) → Location q M key (i+j) g v

theorem Location.frame (hl : Location q M key i d v) (h : WritesIn M N q (6*q)) :
    Location q N key i d v := by
  have hq : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos _) hl.vol
  have := large hq
  exact ⟨hl.valid,hl.vol,(h _ (.inr (by omega))).trans hl.pivot,
    hl.diagonal.frame fun z l _ => h z (.inr (by omega)),
    hl.arcs.frame fun z l _ => h z (.inr (by omega))⟩

theorem Located.frame {F : Frames V} (hl : Located q M key i F) (h : WritesIn M N q (6*q)) :
    Located q N key i F := fun j g v e => (hl j g v e).frame h

variable [DecidableEq V]

private theorem validAt (hd : d.Valid) (L : List V) (j : ℕ) :
    (Isolate.graphAt d L j).Valid := by
  induction L generalizing d j with
  | nil => simpa [Isolate.graphAt] using hd
  | cons v L ih =>
    cases j with
    | zero => exact hd
    | succ j => exact ih (hd.isolate (Indexed.single v)) j

/-- The copy is skipped on an empty list, when there is no arc access.
For a nonempty list the copied arc array and one header store realize
the actual first input slot of the descent. -/
inductive Archive (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) : List V → Mem → Mem → Prop where
  | empty {M : Mem} (halt : run (width q) Isolate.program 2
      ⟨0,(Isolate.entry M (10*q) 0 (base q) (Isolate.stride q)).data⟩ =
        some (base q,2)) : Archive q key d [] M M
  | save {M A B N : Mem} {v : V} {L : List V}
      (copy : Copy.Copied (width q) M A (8*q+2*d.vs.length) (base q+1) (Induce.arcs key d))
      (write : Head (width q) A B (base q) (base q+1+2*d.es.length))
      (go : Isolate.Descent (width q) B N key d (v::L) (10*q) (base q) (Isolate.stride q)) :
      Archive q key d (v::L) M N
theorem Head.run {z : ℕ} (ht : Head w M N b z) :
    Cslib.WordRAM.run w header 2 ⟨0,headData M b z⟩ = some (z,2) :=
  (Executes.of_runs (.single ht.step) (Executes.halt ht.halt)).run_eq

theorem header_bounded {z : ℕ} {s : State 2} (hm : Words w M) (hb : Fits w b)
    (hz : Fits w z) (hr : Runs w header ⟨0,headData M b z⟩ s i) : s.data.Bounded w := by
  apply hr.bounded
  refine ⟨?_,hm⟩
  intro r
  fin_cases r
  · exact hb
  · exact hz


private theorem archive (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (hl : Block.HoldsList (10*q) (L.map key) M) (hlen : L.length ≤ q) :
    ∃ N, Archive q key d L M N ∧ Located q N key 0 (Isolate.frames d L) ∧
      Keep M N 0 (base q) ∧ Words (width q) N := by
  have hq : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos _) hv
  have hb := large hq
  have hi := fit hq
  have hand : 10*q+L.length ≤ base q := by omega
  have room : Fits (width q) (base q+(L.length+1)*Isolate.stride q) :=
    Isolate.room hq hlen (by unfold base; omega)
  have size : 2*d.es.length+1 ≤ Isolate.stride q := by
    unfold Indexed.Data.vol at hv
    unfold Isolate.stride
    omega
  have he : Fits (width q) (base q+1+2*d.es.length) := by
    have hh : Isolate.stride q ≤ (L.length+1)*Isolate.stride q :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos L.length)
    exact room.of_le (by omega)
  obtain ⟨diag,arcs⟩ := Block.holdsList_append_iff.mp hg
  rw [Induce.length_vertices] at arcs
  cases L with
  | nil =>
    refine ⟨M,.empty ?_,?_,Keep.refl _ _ _,hm⟩
    · let z := Isolate.entry M (10*q) 0 (base q) (Isolate.stride q)
      have go : Next (width q) Isolate.program ⟨0,z.data⟩ ⟨21,z.data⟩ := by
        unfold Next
        rw [step_branch (c := .eq 1 2) (t := 21) (by rfl), if_pos (by rfl)]
      have halt : step (width q) Isolate.program ⟨21,z.data⟩ = .halt (base q) :=
        step_halt (s := ⟨21,z.data⟩) (i := 3) rfl
      exact (Executes.of_runs (.single go) (Executes.halt halt)).run_eq
    · intro j g v e
      simp [Isolate.frames] at e
  | cons v L =>
    have len : (Induce.arcs key d).length = 2*d.es.length := Induce.length_words _ _
    have hv' := hv
    unfold Indexed.Data.vol at hv'
    obtain ⟨A,ca⟩ := Copy.copy (j := base q+1) arcs (.inl (by omega))
      (hi.of_le (by omega)) (he.of_le (by omega))
    let B := Function.update A (base q) (base q+1+2*d.es.length)
    have hw : Head (width q) A B (base q) (base q+1+2*d.es.length) := make_header _ _ _ _
    have had : Keep M B 0 (base q) := fun z _ hz =>
      (hw.frame z (by omega)).trans (ca.written.away z (.inl (by omega)))
    have bound : Words (width q) B := by
      intro z
      by_cases hz : z = base q
      · subst z; rw [hw.write]; exact he
      · rw [hw.frame _ hz]
        exact ca.fits hm (hi.of_le (by omega)) _
    have input : Block.HoldsList (base q) (Isolate.slot key d (base q)) B :=
      Block.holdsList_cons_iff.mpr ⟨hw.write,ca.written.held.frame fun z lo _ =>
        hw.frame z (by omega)⟩
    have keys := hl.frame (mem' := B) fun z _ h => had z (by omega) (by
      rw [List.length_map] at h; omega)
    have vs := diag.frame (mem' := B) fun z _ h => had z (by omega) (by
      rw [Induce.length_vertices] at h; omega)
    obtain ⟨N,go⟩ := Isolate.execute _ hn.inj hand keys size room input
    refine ⟨N,.save ca hw go,?_,fun z lo hz =>
      (go.frame z (.inl (by omega))).trans (had z lo hz),
      go.fits bound hand (by omega) room⟩
    intro j g u eq
    have hj : j < (v::L).length := by
      rw [← Isolate.frames_length d]
      exact List.getElem?_eq_some_iff.mp eq |>.choose
    obtain ⟨g',u',e,hkey,hvs,hslot⟩ := go.recover hand keys (by omega) vs j hj
    rw [eq] at e
    cases e
    rw [Isolate.frames_get d (v::L) j hj] at eq
    cases eq
    rw [Nat.zero_add]
    refine ⟨validAt hd _ _,?_,hkey,hvs,hslot⟩
    unfold Indexed.Data.vol
    rw [Isolate.graphAt_vertices]
    exact (Nat.succ_le_succ (Nat.add_le_add_left (Isolate.graphAt_le _ _ _) _)).trans hv

/-- The copy returns the address written by the header store.
There is no preparatory call if the list is empty. -/
def Seed (q : ℕ) (key : V → ℕ) (d : Indexed.Data V) (L : List V) (M B : Mem) : Prop :=
  if L.isEmpty then B = M else
    let m := d.es.length
    let z := base q+1+2*m
    ∃ A, Copy.Copied (width q) M A (8*q+2*d.vs.length) (base q+1) (Induce.arcs key d) ∧
      run (width q) Copy.program (12*m+2)
        ⟨0,(Copy.entry M (8*q+2*d.vs.length) (base q+1) (2*m)).data⟩ =
          some (z,12*m+2) ∧
      Head (width q) A B (base q) z ∧
      run (width q) header 2 ⟨0,headData A (base q) z⟩ = some (z,2) ∧
      (12*m+2)+2 = seedTime d L

theorem Archive.runs (a : Archive q key d L M N) :
    ∃ B t, Seed q key d L M B ∧
      ((L = [] ∧ B = N) ∨
        Isolate.Descent (width q) B N key d L (10*q) (base q) (Isolate.stride q)) ∧
      run (width q) Isolate.program (Isolate.cost d L)
        ⟨0,(Isolate.entry B (10*q) L.length (base q) (Isolate.stride q)).data⟩ =
          some (base q+L.length*Isolate.stride q,t) ∧
      seedTime d L+t ≤ archiveTime d L := by
  cases a with
  | empty halt => exact ⟨_,2,rfl,.inl ⟨rfl,rfl⟩,by simpa [Isolate.cost] using halt,le_rfl⟩
  | @save M A B N v L copy write go =>
    obtain ⟨t,ht,run⟩ := go.halt
    refine ⟨B,t,?_,.inr go,run,Nat.add_le_add_left ht _⟩
    unfold Seed
    rw [if_neg (by simp)]
    refine ⟨A,copy,?_,write,write.run,rfl⟩
    have hc := copy.halt
    rw [show (Induce.arcs key d).length = 2*d.es.length from Induce.length_words _ _,
        show 6*(2*d.es.length)+2=12*d.es.length+2 by omega] at hc
    exact hc


/-! ## The reverse calls -/

def other (q h : ℕ) := if h = q then 2*q else q

theorem other_range (hq : 0 < q) (hh : h = 0 ∨ h = q ∨ h = 2*q) :
    q ≤ other q h ∧ other q h+q ≤ 3*q ∧ (h+q ≤ other q h ∨ other q h+q ≤ h) := by
  unfold other
  split <;> omega

variable [Fintype V]

/-- Only compressKnown is allowed to replace the live bits after the
insertion. It returns them to the bank containing its input. -/
def delivered (q g : ℕ) (T : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (X : Mask V) (v : V) (j : ℕ) : Mem :=
  if flag d X v j = 1 then T else
    match (insert d X v j).1 with
    | none => T
    | some Y => Slots.put T g q key d Y

/-- Compression copies its saved mask only when it succeeds.
The insertion itself already wrote the answer in the small case. -/
def Delivery (q g : ℕ) (T N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (X : Mask V) (v : V) (j : ℕ) : Prop :=
  if flag d X v j = 1 then N = T else
    match (insert d X v j).1 with
    | none => N = T
    | some Y => Scatter.Copied (width q) T N key d Y q (8*q) (5*q) g

structure Applied (q : ℕ) (key : V → ℕ) (i h j : ℕ) (M N : Mem)
    (d : Indexed.Data V) (X : Mask V) (v : V) (t : ℕ) : Prop where
  site : Location q M key i d v
  input : BankAt M key X h
  bound : j ≤ q
  words : Words (width q) M
  run : ∃ T, Reinsert.Prepared (width q) M T key d X v (8*q) h (other q h) j ∧
    Cslib.WordRAM.run (width q) Reinsert.program (Reinsert.insertTime d X v)
      ⟨0,(Reinsert.insertEntry M d (8*q) h (other q h) j (M (10*q+i))).data⟩ =
        some (flag d X v j,Reinsert.insertTime d X v) ∧
    Reinsert.stored T key (other q h) = Reinsert.enlarged d X v ∧
    Location q T key i d v ∧ Words (width q) T ∧
    (∃ B, Guesses.Resume q key d (Reinsert.enlarged d X v) (other q h) j (flag d X v j) T B ∧
      N = delivered q (other q h) B key d X v j ∧ Delivery q (other q h) B N key d X v j) ∧
    let a := Reinsert.resume oracleFree d (Reinsert.stored T key (other q h)) j (flag d X v j)
    a.val = (insert d X v j).1 ∧
    Guesses.charge d (Reinsert.stored T key (other q h)) j (flag d X v j) ≤ 40*a.time ∧
    t = Reinsert.insertTime d X v + 40*a.time + deliverTime d

private theorem act (hl : Location q M key i d v) (hn : Keys.Names key q)
    (hh : h = 0 ∨ h = q ∨ h = 2*q) (hj : j ≤ q) (hm : Words (width q) M)
    (hz : BankAt M key Indexed.zero 0) (hx : BankAt M key X h) :
    ∃ N, Applied q key i h j M N d X v (insert d X v j).2 ∧ WritesIn M N q (6*q) ∧
      Words (width q) N ∧ Reply N key (insert d X v j).1 (other q h) := by
  have hv := hl.vol
  unfold Indexed.Data.vol at hv
  have hw := fit (q := q) (by omega)
  have ho := hw.of_le (show 1 ≤ 14*q by omega)
  obtain ⟨lo,hi,sep⟩ := other_range (by omega : 0 < q) hh
  have hr : Marks M key X h (8*q) := ⟨fun u => by have := hn.lt u; omega,hx⟩
  obtain ⟨T,step⟩ := Reinsert.setup v j hl.valid hn.inj hn.lt hr hl.diagonal
    (by omega : other q h+q ≤ 8*q) sep (hw.of_le (by omega))
  have ht : WritesIn M T q (6*q) := fun z l => step.frame hn.lt z (by omega)
  have wt := step.fits hm ho
  have zt : BankAt T key Indexed.zero 0 := hz.frame hn.lt (ht.keep (.inl (by omega)))
  obtain ⟨B,program,frb,wb,input⟩ := Guesses.execute hl.valid hl.vol hn wt ((hl.frame ht).source wt)
    zt step.output.read lo hi hj (flag d X v j)
  have hb := ht.trans (frb.widen (by omega) le_rfl)
  refine ⟨_,⟨hl,hx,hj,hm,T,step,?_,step.stored_eq,hl.frame ht,wt,⟨B,program,rfl,?_⟩,?_⟩,?_⟩
  · rw [hl.pivot]; exact step.halt
  · unfold Delivery delivered
    split
    · rfl
    rename_i miss
    cases found : (insert d X v j).1 with
    | none => rfl
    | some Y =>
      have out := program.output hn miss
      have source := out Y (show (insert d X v j).1 = some Y from found)
      obtain ⟨P,c⟩ := Scatter.copy (t := other q h) hl.valid hn.lt hn.inj
        (.inr (by omega)) (.inr (by omega)) (hw.of_le (by omega))
        (hw.of_le (by omega)) (hw.of_le (by omega)) (hl.frame hb).diagonal source
      have eq : P = Slots.put B (other q h) q key d Y := by
        have put := (Slots.put_spec wb ho hl.valid hn (other q h) Y).1
        funext z
        by_cases hit : ∃ u, z = key u+other q h
        · obtain ⟨u,rfl⟩ := hit
          exact (c.written u).trans (put u).symm
        rw [c.untouched _ (fun u e => hit ⟨u,e⟩)]
        symm
        apply if_neg
        rintro ⟨_,_,e⟩
        obtain ⟨u,_,hu⟩ := List.any_eq_true.mp e
        have := eq_of_beq hu
        exact hit ⟨u,by omega⟩
      dsimp only; rw [← eq]
      exact c
  · rw [step.stored_eq]
    have h := Guesses.charge_le hl.valid (Reinsert.enlarged d X v) j (flag d X v j)
    exact ⟨rfl,h,rfl⟩
  by_cases hf : flag d X v j = 1
  · rw [delivered,if_pos hf]
    have hv : (insert d X v j).1 = some (Reinsert.enlarged d X v) := by
      simp [insert,continuation,Reinsert.resume,hf]
    rw [hv]
    refine ⟨hb,wb,?_⟩
    intro Y he
    cases he
    exact input
  rw [delivered,if_neg hf]
  cases he : (insert d X v j).1 with
  | none => exact ⟨hb,wb,by intro Y h; cases h⟩
  | some Y =>
    obtain ⟨ha,fr,he⟩ := Slots.put_spec wb ho hl.valid hn (other q h) Y
    exact ⟨hb.trans (fr.widen lo (by omega)),he,by intro Z h; cases h; exact ha⟩

def bank (q : ℕ) : Frames V → ℕ
  | [] => 0
  | _ :: F => other q (bank q F)

omit [DecidableEq V] [Fintype V] in
theorem bank_range (q : ℕ) (F : Frames V) :
    bank q F = 0 ∨ bank q F = q ∨ bank q F = 2*q := by
  cases F with
  | nil => exact .inl rfl
  | cons a F => rw [bank,other]; split <;> simp

/-- An ascent starts with bank zero. A failed recursive result skips the
current insertion. On success, the next input is the preceding output,
and the location proof refers to that same intermediate memory. -/
inductive Ascent (q : ℕ) (key : V → ℕ) (j : ℕ) : ℕ → Frames V → Mem → Mem → ℕ → Prop where
  | nil {M : Mem} {i : ℕ} (h : BankAt M key Indexed.zero 0) : Ascent q key j i [] M M 1
  | skip {M N : Mem} {i t : ℕ} {F : Frames V} {g : Indexed.Data V} {v : V}
      (tail : Ascent q key j (i+1) F M N t) (fail : (unwind j F).1 = none) :
      Ascent q key j i ((g,v)::F) M N (t+1+2)
  | use {M T N : Mem} {i t c : ℕ} {F : Frames V} {g : Indexed.Data V} {v : V} {X : Mask V}
      (tail : Ascent q key j (i+1) F M T t) (ok : (unwind j F).1 = some X)
      (call : Applied q key i (bank q F) j T N g X v c) :
      Ascent q key j i ((g,v)::F) M N (t+c+2)


private theorem ascend {F : Frames V} (hn : Keys.Names key q) (hj : j ≤ q)
    (hm : Words (width q) M) (hz : BankAt M key Indexed.zero 0) (hl : Located q M key i F) :
    ∃ N, Ascent q key j i F M N (unwind j F).2 ∧ WritesIn M N q (6*q) ∧ Words (width q) N ∧
      Reply N key (unwind j F).1 (bank q F) := by
  induction F generalizing i with
  | nil => exact ⟨M,.nil hz,fun _ _ => rfl,hm,by intro X he; cases he; exact hz⟩
  | cons e F ih =>
    rcases e with ⟨g,v⟩
    have lt : Located q M key (i+1) F := by
      intro r d u h
      rw [show i+1+r = i+(r+1) by omega]
      exact hl (r+1) d u h
    obtain ⟨T,tail,frame,words,ans⟩ := ih lt
    cases he : (unwind j F).1 with
    | none =>
      rw [unwind]
      simp only [he]
      exact ⟨T,.skip tail he,frame,words,by intro Y hy; cases hy⟩
    | some X =>
      obtain ⟨N,a,fr,bw,out⟩ := act ((hl 0 g v rfl).frame frame) hn (bank_range q F) hj
        words (hz.frame hn.lt (frame.keep (.inl (by omega)))) (ans X he)
      rw [unwind,bank]
      simp only [he]
      exact ⟨N,.use tail he a,frame.trans fr,bw,out⟩

/-- The budgets are tried in increasing order, stopping at first success.
On failure a new ascent uses precisely the preceding final memory. -/
inductive Attempts (q : ℕ) (key : V → ℕ) (F : Frames V) : ℕ → Mem → Mem → ℕ → Prop where
  | first {M N : Mem} {t : ℕ} (go : Ascent q key 0 0 F M N t) : Attempts q key F 0 M N t
  | more {j t c : ℕ} {M T N : Mem} (past : Attempts q key F j M T t)
      (fail : (trials F j).1 = none) (retry : Ascent q key (j+1) 0 F T N c) :
      Attempts q key F (j+1) M N (t+c+1)
  | stop {j t : ℕ} {M N : Mem} {X : Mask V} (past : Attempts q key F j M N t)
      (ok : (trials F j).1 = some X) : Attempts q key F (j+1) M N (t+2)

private theorem attempts {F : Frames V} (hn : Keys.Names key q) (hk : k ≤ q)
    (hm : Words (width q) M) (hz : BankAt M key Indexed.zero 0) (hl : Located q M key 0 F) :
    ∃ N, Attempts q key F k M N (trials F k).2 ∧ WritesIn M N q (6*q) ∧ Words (width q) N ∧
      Reply N key (trials F k).1 (bank q F) := by
  induction k with
  | zero =>
    obtain ⟨N,go,fr,bw,out⟩ := ascend hn hk hm hz hl
    exact ⟨N,.first go,fr,bw,out⟩
  | succ j ih =>
    obtain ⟨T,past,fr,bw,out⟩ := ih (by omega)
    cases he : (trials F j).1 with
    | none =>
      have hz' : BankAt T key Indexed.zero 0 := hz.frame hn.lt (fr.keep (.inl (by omega)))
      obtain ⟨N,go,fr',bw',out'⟩ := ascend hn hk bw hz' (hl.frame fr)
      rw [trials]
      simp only [he]
      exact ⟨N,.more past he go,fr.trans fr',bw',out'⟩
    | some X =>
      rw [trials]
      simp only [he]
      rw [he] at out
      exact ⟨T,.stop past he,fr,bw,out⟩


/-! ## Final transfer and the complete memory history -/

def Transfer (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (x : Option (Mask V)) (s : ℕ) : Prop :=
  match x with
  | none => N = M
  | some Y => Scatter.Copied (width q) M N key d Y q (8*q) s (7*q)

omit [DecidableEq V] [Fintype V] in
theorem Transfer.moves {x : Option (Mask V)} (ht : Transfer q M N key d x h) :
    ∃ c ≤ 9*d.vs.length+2, Slots.Moves (width q) M N c ∧ WritesIn M N (7*q) (8*q) := by
  cases x with
  | none =>
    change N = M at ht
    subst N
    exact ⟨0,Nat.zero_le _,.nil _,fun _ _ => rfl⟩
  | some Y =>
    change Scatter.Copied _ _ _ _ _ _ _ _ _ _ at ht
    exact ⟨_,le_rfl,.bank ht,fun z hz => ht.frame z (by omega)⟩

/-- A single history starting at the live graph and the merged mask.
The list and descent each occur once, outside all the budget trials. -/
structure Execution (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (W : Mask V) (k : ℕ) : Prop where
  valid : d.Valid
  volume : d.vol ≤ q
  budget : k ≤ q
  names : Keys.Names key q
  words : Words (width q) M
  graph : GraphAt M key d (8*q)
  mask : Marks M key W (7*q) (8*q)
  trace : let L := (d.list W).val
          let F := Isolate.frames d L
          ∃ U A B T, Cleared q M U key d ∧
            Reinsert.Extracted (width q) U A key d W (8*q) (7*q) (10*q) ∧
            Words (width q) A ∧ Archive q key d L A B ∧ Words (width q) B ∧
            Located q B key 0 F ∧ Words (width q) T ∧
            Attempts q key F k B T (result d W k).2 ∧ Reply T key (result d W k).1 (bank q F) ∧
            Transfer q T N key d (result d W k).1 (bank q F)

theorem execute (hd : d.Valid) (hv : d.vol ≤ q) (hk : k ≤ q) (hn : Keys.Names key q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q)) (hW : Marks M key W (7*q) (8*q)) :
    ∃ N, Execution q M N key d W k ∧ Words (width q) N ∧
      Keep M N (Slots.stride q) (42*(q*q)) ∧
      Reply N key (d.restore oracleFree W k).val (7*q) := by
  have hq : 0 < q := Nat.lt_of_lt_of_le (Nat.succ_pos _) hv
  have hw := fit hq
  have hb := large hq
  have hv' := hv
  unfold Indexed.Data.vol at hv'
  obtain ⟨U,cu⟩ := clear hd hn hg hm (hw.of_le (by omega))
  have gu : GraphAt U key d (8*q) :=
    Block.HoldsList.frame hg (fun z lo _ => cu.frame z (.inr (by omega)))
  have wu : Marks U key W (7*q) (8*q) :=
    ⟨hW.below,fun v => (cu.frame _ (.inr (by omega))).trans (hW.read v)⟩
  obtain ⟨A,ex⟩ := Reinsert.extract (w := width q) (p := 10*q) wu gu.diagonal
    (by omega) (hw.of_le (by omega))
  have wa := ex.fits cu.words (hw.of_le (by omega)) (hw.of_le (by omega))
    (by omega) (hw.of_le (by omega))
  have ga : GraphAt A key d (8*q) :=
    Block.HoldsList.frame gu fun z _ hi => ex.written.away z (.inl (by
      rw [Induce.length_pack] at hi; omega))
  let L := (d.list W).val
  let F := Isolate.frames d L
  have hl : L.length ≤ q := by
    unfold L
    rw [Indexed.Data.val_list]
    exact (List.length_filter_le _ _).trans (by omega)
  obtain ⟨B,ar,loc,kb,wb⟩ := archive (L := L) hd hn hv wa ga ex.written.held hl
  have zb : BankAt B key Indexed.zero 0 := by
    intro v
    have := hn.lt v
    rw [kb _ (by omega) (by omega),ex.written.away _ (.inl (by omega))]
    exact cu.zero v
  have gb : GraphAt B key d (8*q) := Block.HoldsList.frame ga fun z lo hi =>
    kb z (by omega) (by rw [Induce.length_pack] at hi; omega)
  obtain ⟨T,att,fT,wT,rT⟩ := attempts hn hk wb zb loc
  have gt : GraphAt T key d (8*q) := Block.HoldsList.frame gb (fun z l _ =>
    fT z (.inr (by omega)))
  have small : bank q F + q ≤ 3*q := by have := bank_range q F; omega
  have done : ∃ N, Transfer q T N key d (result d W k).1 (bank q F) ∧
      Reply N key (result d W k).1 (7*q) := by
    cases he : (result d W k).1 with
    | none => exact ⟨T,rfl,by intro Y hy; cases hy⟩
    | some Y =>
      obtain ⟨N,hN⟩ := Scatter.copy (w := width q) (s := bank q F) (t := 7*q)
        hd hn.lt hn.inj (.inl (by omega)) (.inr (by omega))
        (hw.of_le (by omega)) (hw.of_le (by omega)) (hw.of_le (by omega)) gt.diagonal
        (rT Y he)
      exact ⟨N,hN,by intro Z hz; cases hz; exact hN.written⟩
  obtain ⟨N,mv,reply⟩ := done
  obtain ⟨_,_,run,fw⟩ := mv.moves
  refine ⟨N,⟨hd,hv,hk,hn,hm,hg,hW,U,A,B,T,cu,ex,wa,ar,wb,loc,wT,att,rT,mv⟩,
    run.fits (hw.of_le (by omega)) wT,?_,?_⟩
  · intro z lo hi
    unfold Slots.stride at lo
    have hlen : (Reinsert.keys key d W).length ≤ q := by
      simpa only [Reinsert.keys,List.length_map] using hl
    rw [fw z (.inr (by omega)),fT z (.inr (by omega)),
      kb z (by omega) (by unfold base; omega),ex.written.away z (.inr (by omega)),
      cu.frame z (.inr (by omega))]
  · rw [← result_eq]
    exact reply


/-- Timed subroutine calls in order. Each transition has a witness
for the output memory in addition to the numerical return value.
The allowance at each insertion covers the key extraction and subset loop
as well as the indexed accumulator. Ascent and Attempts include trial control. -/
theorem Execution.measured (e : Execution q M N key d W k) :
    let L := (d.list W).val
    let F := Isolate.frames d L
    let x := (d.restore oracleFree W k).val
    ∃ U A B D T t a c,
      Cleared q M U key d ∧
      run (width q) clearProgram (5*d.vs.length+2) ⟨0,cleared M q d⟩ =
        some (0,5*d.vs.length+2) ∧
      Reinsert.Extracted (width q) U A key d W (8*q) (7*q) (10*q) ∧
      run (width q) Reinsert.program (Reinsert.listTime d W)
        ⟨0,(Reinsert.listEntry U d (8*q) (7*q) (10*q)).data⟩ =
          some (10*q+L.length,Reinsert.listTime d W) ∧
      Seed q key d L A B ∧
      ((L = [] ∧ B = D) ∨
        Isolate.Descent (width q) B D key d L (10*q) (base q) (Isolate.stride q)) ∧
      run (width q) Isolate.program (Isolate.cost d L)
        ⟨0,(Isolate.entry B (10*q) L.length (base q) (Isolate.stride q)).data⟩ =
          some (base q+L.length*Isolate.stride q,t) ∧
      Located q D key 0 F ∧ Attempts q key F k D T a ∧
      Reply T key x (bank q F) ∧ Transfer q T N key d x (bank q F) ∧
      Slots.Moves (width q) T N c ∧
      (5*d.vs.length+2) + Reinsert.listTime d W + (seedTime d L+t) + a + c + 1 ≤
        charge d W k := by
  obtain ⟨U,A,D,T,cl,ex,_,ar,_,loc,_,att,reply,give⟩ := e.trace
  obtain ⟨B,t,seed,down,halt,ht⟩ := ar.runs
  obtain ⟨c,hc,moves,_⟩ := give.moves
  rw [result_eq] at reply give
  refine ⟨U,A,B,D,T,t,(result d W k).2,c,cl,cl.halt,ex,?_,seed,down,halt,
    loc,att,reply,give,moves,?_⟩
  · simpa only [Reinsert.keys,List.length_map] using ex.halt
  · unfold charge
    omega

end DFVS.Flat.Restoration
