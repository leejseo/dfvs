import DFVS.RamPacked
import CslibFrontier.Computability.WordRAM.ListArray

/-!
# A one-word projection of the continuation array

The three registers are the next free address, constant one, and a transfer
register. Each block is executed inside an arbitrary program context. At a
call the transfer register is supplied by the caller. No encoding of all
the locals of a continuation in one word is assumed.
-/

namespace DFVS.Flat.Stack

open Cslib.WordRAM

abbrev Block := Program .standard 3

def setup (base : ℕ) : Block := [.op (.const 0 base), .op (.const 1 1)]
def push : Block := [.op (.store 0 2), .op (.bin .add 0 0 1)]
def pop : Block := [.op (.bin .sub 0 0 1), .op (.load 2 0)]

def ready (x : Data 3) (base : ℕ) : Data 3 := (x.set 0 base).set 1 1
def pushed (x : Data 3) : Data 3 := (x.write (x.regs 0) (x.regs 2)).set 0 (x.regs 0 + 1)
def popped (x : Data 3) : Data 3 := (x.set 0 (x.regs 0 - 1)).set 2 (x.mem (x.regs 0 - 1))

variable {w base : ℕ} {x : Data 3}

/-- Two consecutive successful operations, relocated to the end of a prefix. -/
private theorem pair_runs (l r : Block) (u v : Op .standard 3) {y z : Data 3}
    (h₁ : u.eval w x = some y) (h₂ : v.eval w y = some z) :
    Runs w (l ++ [.op u,.op v] ++ r) ⟨l.length,x⟩ ⟨l.length + 2,z⟩ 2 := by
  let p := l ++ [.op u,.op v] ++ r
  have f₁ : p[l.length]? = some (.op u) := by
    rw [show p = l ++ ([.op u,.op v] ++ r) by simp [p],
      List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have f₂ : p[l.length + 1]? = some (.op v) := by
    rw [show p = l ++ ([.op u,.op v] ++ r) by simp [p],
      List.getElem?_append_right (Nat.le_succ _), show l.length.succ - l.length = 1 by omega]
    rfl
  have a : Next w p ⟨l.length,x⟩ ⟨l.length + 1,y⟩ :=
    step_op (s := ⟨l.length,x⟩) f₁ h₁
  have b : Next w p ⟨l.length + 1,y⟩ ⟨l.length + 2,z⟩ :=
    step_op (s := ⟨l.length + 1,y⟩) f₂ h₂
  exact .tail _ _ _ 1 (.single a) b

theorem setup_runs (l r : Block) (hb : Fits w base) (hw : Fits w 1) :
    Runs w (l ++ setup base ++ r) ⟨l.length,x⟩ ⟨l.length + 2,ready x base⟩ 2 :=
  pair_runs l r (.const 0 base) (.const 1 1) (Data.put_of_fits hb) (Data.put_of_fits hw)

theorem push_runs (l r : Block) (one : x.regs 1 = 1) (room : Fits w (x.regs 0 + 1)) :
    Runs w (l ++ push ++ r) ⟨l.length,x⟩ ⟨l.length + 2,pushed x⟩ 2 := by
  apply pair_runs l r (.store 0 2) (.bin .add 0 0 1) (by rfl)
  rw [Op.eval_bin,Data.write_regs,one]
  exact Data.put_of_fits room

theorem pop_runs (l r : Block) (one : x.regs 1 = 1) (hp : Fits w (x.regs 0)) :
    Runs w (l ++ pop ++ r) ⟨l.length,x⟩ ⟨l.length + 2,popped x⟩ 2 := by
  apply pair_runs l r (.bin .sub 0 0 1) (.load 2 0) (y := x.set 0 (x.regs 0 - 1))
  · rw [Op.eval_bin,one]
    exact Data.put_of_fits (hp.of_le (Nat.sub_le _ _))
  · simp [popped]

theorem pushed_away {a : ℕ} (h : a ≠ x.regs 0) : (pushed x).mem a = x.mem a := by
  simp [pushed,h]

/-- Every live cell contains the label of its corresponding entry.
All other cells can have arbitrary bounded contents. -/
structure Live {A : Type*} (label : A → Fin (2^w)) (base : ℕ) (a : Array A) (x : Data 3) : Prop where
  bounded : x.Bounded w
  sp : x.regs 0 = base + a.size
  one : x.regs 1 = 1
  cell : ∀ i (hi : i < a.size), x.mem (base + i) = (label a[i]).val

variable {A : Type*} {label : A → Fin (2^w)} {a : Array A}

theorem live_setup (hx : x.Bounded w) (hb : Fits w base) (hw : Fits w 1) :
    Live label base #[] (ready x base) := by
  refine ⟨(setup_runs (x := x) [] [] hb hw).bounded hx, ?_, ?_, ?_⟩
  · simp [ready]
  · simp [ready]
  · simp

theorem Live.supply (h : Live label base a x) (v : Fin (2^w)) :
    Live label base a (x.set 2 v.val) := by
  refine ⟨h.bounded.set v.isLt, ?_, ?_, h.cell⟩
  · simp [h.sp]
  · simp [h.one]

theorem Live.push_entry (h : Live label base a x) (v : A) (input : x.regs 2 = (label v).val)
    (room : Fits w (base + a.size + 1)) (l r : Block) :
    Runs w (l ++ push ++ r) ⟨l.length,x⟩ ⟨l.length + 2,pushed x⟩ 2 ∧
      Live label base (a.push v) (pushed x) := by
  have hr := push_runs l r h.one (by rw [h.sp]; exact room)
  refine ⟨hr, hr.bounded h.bounded, ?_, ?_, ?_⟩
  · simp [pushed,h.sp,Nat.add_assoc]
  · simp [pushed,h.one]
  intro i hi
  rw [Array.size_push] at hi
  by_cases old : i < a.size
  · rw [pushed_away (by rw [h.sp]; omega), h.cell i old, Array.getElem_push_lt old]
  · have he : i = a.size := by omega
    subst i
    simp [pushed,h.sp,input]

theorem Live.pop_entry (h : Live label base a x) (hne : a.size ≠ 0) (l r : Block) :
    Runs w (l ++ pop ++ r) ⟨l.length,x⟩ ⟨l.length + 2,popped x⟩ 2 ∧
      Live label base a.pop (popped x) ∧
      (popped x).regs 2 = (label (a[a.size - 1]'(by omega))).val := by
  have hr := pop_runs l r h.one (h.bounded.1 0)
  have dec : x.regs 0 - 1 = base + (a.size - 1) := by rw [h.sp]; omega
  refine ⟨hr, ⟨hr.bounded h.bounded, ?_, ?_, ?_⟩, ?_⟩
  · simp [popped,dec]
  · simp [popped,h.one]
  · intro i hi
    rw [Array.getElem_pop]
    exact h.cell _ _
  · simp [popped,dec,h.cell _ (show a.size - 1 < a.size by omega)]

open Indexed.ArrayStack

variable {α : Type} {encodeWord : Indexed.Control.Frame → Fin (2^w)}

/-- The continuation array at a dispatcher state. -/
def frames : Machine w α → Array Indexed.Control.Frame
  | .run _ a _ _ => a
  | _ => #[]

/-- Expected data after the stack part of one tick. Supplying the label is
an input convention, outside the push block. -/
def advance (label : Indexed.Control.Frame → Fin (2^w)) : Machine w α → Data 3 → Data 3
  | .run (.call _ k) _ _ _, d => pushed (d.set 2 (label (Indexed.Control.frame k)).val)
  | .run (.ret _) a _ _, d => if a.size = 0 then d else popped d
  | _, d => d

/-- One macro instance. On a nonempty return we also require that the
transfer register receives exactly the label of the resumed frame. -/
def Macro (label : Indexed.Control.Frame → Fin (2^w)) (l r : Block) :
    Machine w α → Data 3 → Data 3 → ℕ → Prop
  | .run (.call _ k) _ _ _, d, e, n =>
    Runs w (l ++ push ++ r) ⟨l.length, d.set 2 (label (Indexed.Control.frame k)).val⟩
      ⟨l.length + 2,e⟩ n
  | .run (.ret _) a _ _, d, e, n =>
    if h : a.size = 0 then e = d ∧ n = 0 else
      Runs w (l ++ pop ++ r) ⟨l.length,d⟩ ⟨l.length + 2,e⟩ n ∧
        e.regs 2 = (label (top a h)).val
  | _, d, e, n => e = d ∧ n = 0

theorem advance_spec (high : Indexed.Control.Last w) (z : Machine w α)
    (h : Live encodeWord base (frames z) x) (ok : tickAt high z ≠ .overflow)
    (room : Fits w (base + (sp (tickAt high z)).val)) (l r : Block) :
    Live encodeWord base (frames (tickAt high z)) (advance encodeWord z x) ∧
      Macro encodeWord l r z x (advance encodeWord z x) (cellOps high 2 1 1 z) := by
  cases z with
  | overflow => exact (ok rfl).elim
  | done => exact ⟨h, rfl, rfl⟩
  | run pc a fits typed =>
    change Live encodeWord base a x at h
    cases pc with
    | step => exact ⟨h, rfl, rfl⟩
    | call p k =>
      have ha : a.size < high.val.val := by
        by_contra he
        exact ok (by simp [tickAt,he])
      simp only [tickAt,dif_pos ha,sp,Array.size_push] at room
      simp only [tickAt,dif_pos ha,frames,advance,Macro,cellOps,if_pos ha]
      have hh := h.supply (encodeWord (Indexed.Control.frame k))
      exact (hh.push_entry (Indexed.Control.frame k) (by simp)
        (by simpa [Nat.add_assoc] using room) l r).symm
    | ret v =>
      by_cases ha : a.size = 0
      · have he : a = #[] := Array.eq_empty_of_size_eq_zero ha
        simp only [tickAt,dif_pos ha,frames,advance,Macro,cellOps,if_pos ha]
        rw [he] at h
        simp [h]
      · simp only [tickAt,dif_neg ha,frames,resumeAt,advance,Macro,cellOps,if_neg ha]
        obtain ⟨hr,h',out⟩ := h.pop_entry ha l r
        exact ⟨h',hr,out⟩

/-- The transfer and pointer registers and memory after each projected tick. -/
def trace (high : Indexed.Control.Last w) (label : Indexed.Control.Frame → Fin (2^w))
    (p : Indexed.Code α) (base : ℕ) (x : Data 3) : ℕ → Data 3
  | 0 => ready x base
  | i + 1 => advance label ((tickAt high)^[i] (start w p)) (trace high label p base x i)

/-- For every prefix, every live word equals the indicated frame projection.
The next stack operation takes exactly the charged number of instructions,
at any occurrence of its two-instruction block in the enclosing program. -/
theorem label_trace (high : Indexed.Control.Last w) (label : Indexed.Control.Frame → Fin (2^w))
    (p : Indexed.Code α) (hx : x.Bounded w) (hw : Fits w 1) (room : Fits w (base + depth p))
    (i : ℕ) (l r : Block) :
    Live label base (frames ((tickAt high)^[i] (start w p))) (trace high label p base x i) ∧
      Macro label l r ((tickAt high)^[i] (start w p))
        (trace high label p base x i) (trace high label p base x (i+1))
        (cellOps high 2 1 1 ((tickAt high)^[i] (start w p))) := by
  have h : depth p < 2^w := room.of_le (Nat.le_add_left _ _)
  have step (j : ℕ)
      (hj : Live label base (frames ((tickAt high)^[j] (start w p)))
        (trace high label p base x j)) := by
    have hm := simulate_depth high p h (j+1)
    have hr := (peak high p h).1 (j+1)
    rw [Function.iterate_succ_apply'] at hm hr
    have good : ∀ {z : Machine w α} {q}, Matches z q → z ≠ .overflow := by
      intro z q m
      cases m <;> simp
    exact advance_spec high _ hj (good hm) (room.of_le (Nat.add_le_add_left hr _)) l r
  have live : Live label base (frames ((tickAt high)^[i] (start w p)))
      (trace high label p base x i) := by
    induction i with
    | zero => exact live_setup hx (room.of_le (Nat.le_add_right _ _)) hw
    | succ i ih =>
      rw [Function.iterate_succ_apply',trace]
      exact (step i ih).1
  exact ⟨live, (step i live).2⟩

/-- Setup and the projected stack operations over a complete execution.
Charges exclude provision of the input word and the caller's dispatch. -/
theorem instruction_count (high : Indexed.Control.Last w) (p : Indexed.Code α)
    (h : depth p < 2^w) :
    2 + bill (tickAt high) (cellOps high 2 1 1) p.time (start w p) = 2 + 4*calls p ∧
      2 + 4*calls p ≤ 2*p.time := by
  rw [cell_ops_exact high p h]
  have := calls_bound p
  omega

/-- A fixed block sets the stack pointer from the array length in cell zero.
This works for every input length without a change to the program text. -/
def setupInput : Block := [.op (.const 1 1), .op (.load 0 0), .op (.bin .add 0 0 1)]

theorem setupInput_runs (input : List ℕ) (r : Block) (hb : Fits w (input.length+1)) :
    Runs w (setupInput ++ r) (State.init input)
      ⟨3,ready (.init input) (input.length+1)⟩ 3 := by
  let d : Data 3 := .init input
  let d' := (d.set 1 1).set 0 input.length
  have h : Runs w (setupInput ++ r) (State.init input) ⟨2,d'⟩ 2 :=
    pair_runs [] (.op (.bin .add 0 0 1)::r) (.const 1 1) (.load 0 0)
      (Data.put_of_fits (hb.of_le (by omega : 1 ≤ input.length+1))) rfl
  refine .tail _ _ _ 2 h ?_
  apply step_op (o := .bin .add 0 0 1) (by rfl)
  change Data.put w d' 0 (input.length+1) = _
  rw [Data.put_of_fits hb]
  congr 1
  unfold d'
  rw [Data.set_set]
  apply Data.ext
  · funext i
    simp [d,ready,Function.update_apply]
    split_ifs <;> simp_all
  · rfl

theorem advance_below (z : Machine w α) (h : Live encodeWord base (frames z) x)
    (j : ℕ) (hj : j < base) : (advance encodeWord z x).mem j = x.mem j := by
  cases z with
  | run pc a _ _ =>
    cases pc with
    | call p f =>
      have he : j ≠ x.regs 0 := by rw [h.sp]; omega
      simp [advance,pushed,he]
    | ret v => simp only [advance]; split <;> rfl
    | step => rfl
  | _ => rfl

/-- Two adjacent CSLib arrays at every prefix. The first contains the length
and the untouched input. The second contains exactly the live labels. -/
theorem arrays (high : Indexed.Control.Last w)
    (label : Indexed.Control.Frame → Fin (2^w)) (p : Indexed.Code α)
    (input : List ℕ) (hi : InputFits w input)
    (room : Fits w (input.length+1+depth p)) (i : ℕ) :
    let a := frames ((tickAt high)^[i] (start w p))
    let d := trace high label p (input.length+1) (Data.init input) i
    Cslib.WordRAM.Block.HoldsList 0
      ((input.length :: input) ++ a.toList.map (fun f => (label f).val)) d.mem := by
  have hw := room.of_le (show 1 ≤ input.length+1+depth p by omega)
  have live (j : ℕ) := (label_trace high label p (Data.Bounded.init hi) hw room j [] []).1
  have below (j : ℕ) (hj : j < input.length+1) :
      (trace high label p (input.length+1) (Data.init input) i).mem j =
        (Data.init (r := 3) input).mem j := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [trace,advance_below _ (live i) _ hj,ih]
  have raw : Cslib.WordRAM.Block.HoldsList 0 (input.length :: input)
      (Data.init (r := 3) input).mem := by
    refine Cslib.WordRAM.Block.holdsList_cons_iff.mpr ⟨rfl,?_⟩
    intro j
    change (Data.init (r := 3) input).mem (1+j.val) = input[j.val]
    rw [Nat.add_comm 1 j.val,Data.init_mem_succ]
    simp [List.getD]
  dsimp only
  apply Cslib.WordRAM.Block.HoldsList.append
  · exact raw.frame (fun j _ hj => below j (by simpa using hj))
  · rw [Nat.zero_add,List.length_cons]
    have hl := live i
    generalize frames _ = a at hl ⊢
    intro j
    have hj : j.val < a.size := by simpa using j.isLt
    change (trace high label p (input.length+1) (Data.init input) i).mem
      (input.length+1+j.val) = (a.toList.map (fun f => (label f).val))[j.val]
    simp only [List.getElem_map,Array.getElem_toList]
    exact hl.cell _ hj

theorem packed_room {n : ℕ} (es : List (Fin n × Fin n)) (k : ℕ) (input : List ℕ)
    (hlen : input.length ≤ 2*(n+es.length+1)) :
    Fits (Indexed.Size.bits ⟨n,es.length,k⟩)
      (input.length+1+depth (Indexed.Packed.program n es k)) := by
  let s := Indexed.Size.mk n es.length k
  have hv : s.volume ≤ s.limit := by
    rw [s.limit_eq]
    exact Nat.le_mul_of_pos_left s.volume (Nat.two_pow_pos _)
  have hd : depth (Indexed.Packed.program n es k) < s.limit :=
    (depth_lt_time _).trans_le (Indexed.Packed.program_spec n es k).2.1
  have hs : 0 < s.stride := Nat.mul_pos (by decide : 0 < 32) (Nat.pow_pos (Nat.succ_pos _))
  have hf : (s.limit+1)*64 < 2^s.bits :=
    (Nat.le_mul_of_pos_right _ hs).trans_lt s.room
  change input.length ≤ 2*s.volume at hlen
  exact lt_of_le_of_lt (by omega) hf

/-- Stack operations of the full certificate solver can share the input
bank. This result concerns the projected words only. -/
theorem packed {n : ℕ} (es : List (Fin n × Fin n)) (k : ℕ) (input : List ℕ)
    (hlen : input.length ≤ 2*(n+es.length+1))
    (hi : InputFits (Indexed.Size.bits ⟨n,es.length,k⟩) input)
    (label : Indexed.Control.Frame → Fin (2^(Indexed.Size.bits ⟨n,es.length,k⟩))) :
    let w := Indexed.Size.bits ⟨n,es.length,k⟩
    let high := Indexed.Control.ones w
    let p := Indexed.Packed.program n es k
    (∀ r : Block, Runs w (setupInput ++ r) (State.init input)
      ⟨3,ready (.init input) (input.length+1)⟩ 3) ∧
    (∀ i : ℕ, Cslib.WordRAM.Block.HoldsList 0
      ((input.length :: input) ++ (frames ((tickAt high)^[i] (start w p))).toList.map
        (fun f => (label f).val)) (trace high label p (input.length+1) (.init input) i).mem) ∧
    3 + bill (tickAt high) (cellOps high 2 1 1) p.time (start w p) = 3 + 4*calls p ∧
      3 + 4*calls p ≤ 2*p.time+1 := by
  have hr := packed_room es k input hlen
  have hd := (hr.of_le (Nat.le_add_left _ _))
  have hc := instruction_count (Indexed.Control.ones _) (Indexed.Packed.program n es k) hd
  refine ⟨fun r => setupInput_runs input r (hr.of_le (Nat.le_add_right _ _)),
    arrays _ label _ input hi hr, ?_⟩
  omega

end DFVS.Flat.Stack
