import CslibFrontier.Computability.WordRAM.Defs

/-!
# Relocating a standard Word RAM into a caller's register file and memory

The worker addresses its memory from zero. The caller stores that address
space starting at an offset held in a reserved register. One other reserved
register supplies translated addresses and receives the return word. All
other registers outside the worker image are preserved, as is every memory
word outside the translated interval.
-/
namespace DFVS.Flat.Link
open Cslib.WordRAM

structure Layout (r R : ℕ) where
  reg : Fin r → Fin R
  base : Fin R
  temp : Fin R
  inj : Function.Injective reg
  base_ne : ∀ i, base ≠ reg i
  temp_ne : ∀ i, temp ≠ reg i
  sep : base ≠ temp

variable {r R w W off : ℕ} {L : Layout r R} {x : Data r} {y z t : Data R}

def Layout.low (h : r+2 ≤ R) : Layout r R where
  reg i := ⟨i.val,by omega⟩
  base := ⟨r,by omega⟩
  temp := ⟨r+1,by omega⟩
  inj := fun _ _ he => Fin.ext (congrArg (fun i : Fin R => i.val) he)
  base_ne := fun i he => by have := congrArg Fin.val he; simp only at this; omega
  temp_ne := fun i he => by have := congrArg Fin.val he; simp only at this; omega
  sep := fun he => by have := congrArg Fin.val he; simp only at this; omega

/-- Only word addresses of the source are represented in the caller. -/
structure View (L : Layout r R) (w off : ℕ) (x : Data r) (y : Data R) : Prop where
  regs : ∀ i, y.regs (L.reg i) = x.regs i
  base : y.regs L.base = off
  mem : ∀ a, Fits w a → y.mem (off+a) = x.mem a

/-- The frame compares two states of the caller. The base register is
protected as well as all registers reserved by the caller. -/
structure Frame (L : Layout r R) (w off : ℕ) (y z : Data R) : Prop where
  regs : ∀ i, i ≠ L.temp → (∀ j, i ≠ L.reg j) → z.regs i = y.regs i
  mem : ∀ a, a < off ∨ off+2^w ≤ a → z.mem a = y.mem a

theorem Frame.refl (L : Layout r R) (w off : ℕ) (y : Data R) :
    Frame L w off y y := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem Frame.trans (a : Frame L w off y z) (b : Frame L w off z t) :
    Frame L w off y t :=
  ⟨fun i hi hj => (b.regs i hi hj).trans (a.regs i hi hj),
   fun i hi => (b.mem i hi).trans (a.mem i hi)⟩

theorem Frame.base (h : Frame L w off y z) : z.regs L.base = y.regs L.base :=
  h.regs _ L.sep L.base_ne

theorem View.set (h : View L w off x y) (i : Fin r) (v : ℕ) :
    View L w off (x.set i v) (y.set (L.reg i) v) := by
  refine ⟨?_,?_,h.mem⟩
  · intro j
    by_cases eq : j = i
    · subst j; simp
    simp only [Data.set_regs,Function.update_of_ne eq,Function.update_of_ne (L.inj.ne eq),h.regs]
  · rw [Data.set_regs,Function.update_of_ne (L.base_ne i),h.base]

theorem Frame.set (L : Layout r R) (w off : ℕ) (y : Data R) (i : Fin r) (v : ℕ) :
    Frame L w off y (y.set (L.reg i) v) :=
  ⟨fun _ _ hi => Function.update_of_ne (hi i) _ _,fun _ _ => rfl⟩

theorem View.temp (h : View L w off x y) (v : ℕ) :
    View L w off x (y.set L.temp v) := by
  refine ⟨?_,?_,h.mem⟩
  · intro j
    rw [Data.set_regs,Function.update_of_ne (L.temp_ne j).symm,h.regs]
  · rw [Data.set_regs,Function.update_of_ne L.sep,h.base]

theorem Frame.temp (L : Layout r R) (w off : ℕ) (y : Data R) (v : ℕ) :
    Frame L w off y (y.set L.temp v) :=
  ⟨fun _ hi _ => Function.update_of_ne hi _ _,fun _ _ => rfl⟩

theorem View.write (h : View L w off x y) (a v : ℕ) :
    View L w off (x.write a v) (y.write (off+a) v) := by
  refine ⟨h.regs,h.base,?_⟩
  intro i hi
  by_cases eq : i = a
  · subst i; simp
  rw [Data.write_mem,Data.write_mem,Function.update_of_ne eq,
    Function.update_of_ne (by omega : off+i ≠ off+a),h.mem i hi]

theorem Frame.write (L : Layout r R) (off : ℕ) (y : Data R) {a : ℕ} (ha : Fits w a) (v : ℕ) :
    Frame L w off y (y.write (off+a) v) := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro i hi
  unfold Fits at ha
  exact Function.update_of_ne (by omega) _ _

/-- The extra bit suffices for the full high bank. -/
theorem high_room (hw : w+1 ≤ W) : 2^w + 2^w ≤ 2^W := by
  have h := Nat.pow_le_pow_right (n := 2) Nat.two_pos hw
  rw [pow_succ] at h
  omega

theorem address (room : off+2^w ≤ 2^W) {a : ℕ} (ha : Fits w a) : Fits W (off+a) := by
  unfold Fits at *
  omega

/-- Arithmetic that fits at the source width still fits at the target width. -/
theorem widen (room : off+2^w ≤ 2^W) : w ≤ W := by
  by_contra! bad
  have hi := Nat.pow_le_pow_right (n := 2) Nat.two_pos (show W+1 ≤ w by omega)
  rw [pow_succ] at hi
  have := Nat.two_pow_pos W
  omega

def rename (L : Layout r R) : Cond r → Cond R
  | .eq a b => .eq (L.reg a) (L.reg b)
  | .lt a b => .lt (L.reg a) (L.reg b)

theorem View.holds (h : View L w off x y) (c : Cond r) :
    (rename L c).Holds y ↔ c.Holds x := by
  cases c <;> simp [rename,h.regs]

/-- For a load or store, form the physical address in the scratch
register. Otherwise the first instruction leaves all data unchanged. -/
def prepare (L : Layout r R) : Op .standard r → Op .standard R
  | .load _ a | .store a _ => .bin .add L.temp L.base (L.reg a)
  | _ => .copy L.temp L.temp

def finish (L : Layout r R) : Op .standard r → Op .standard R
  | .const d v => .const (L.reg d) v
  | .copy d s => .copy (L.reg d) (L.reg s)
  | .alu f d args => .alu f (L.reg d) (L.reg ∘ args)
  | .load d _ => .load (L.reg d) L.temp
  | .store _ s => .store L.temp (L.reg s)

theorem pad (W : ℕ) (L : Layout r R) (y : Data R) :
    (Op.copy (B := .standard) L.temp L.temp).eval W y = some y := by
  rw [Op.eval_copy,Data.set_eq_self]

theorem View.address (h : View L w off x y) (room : off+2^w ≤ 2^W)
    (hx : x.Bounded w) (a : Fin r) :
    (Op.bin .add L.temp L.base (L.reg a)).eval W y = some (y.set L.temp (off+x.regs a)) := by
  rw [Op.eval_bin,BinOp.eval,h.base,h.regs]
  exact Data.put_of_fits (Link.address room (hx.1 a))

/-- Simulation of a data instruction, including aliasing of source
registers and boundedness of translated memory addresses. -/
theorem View.eval (h : View L w off x y) (room : off+2^w ≤ 2^W)
    (hx : x.Bounded w) {o : Op .standard r} {x' : Data r}
    (ho : ¬o.ReadsWidth) (he : o.eval w x = some x') :
    ∃ m z, (prepare L o).eval W y = some m ∧ (finish L o).eval W m = some z ∧
      View L w off x' z ∧ Frame L w off y z := by
  have hw := Op.eval_mono_width ho he (widen room)
  cases o with
  | const d v =>
    obtain ⟨hv,rfl⟩ := Data.put_eq_some.mp hw
    exact ⟨y,_,pad _ _ _,Data.put_of_fits hv,h.set d v,Frame.set ..⟩
  | copy d s =>
    cases he
    refine ⟨y,_,pad _ _ _,?_,h.set d (x.regs s),Frame.set ..⟩
    rw [finish,Op.eval_copy,h.regs]
  | alu f d args =>
    obtain ⟨v,ev,hv,rfl⟩ := Op.eval_alu_eq_some.mp hw
    refine ⟨y,_,pad _ _ _,?_,h.set d v,Frame.set ..⟩
    have eq : y.regs ∘ (L.reg ∘ args) = x.regs ∘ args := funext (fun i => h.regs (args i))
    rw [finish,Op.eval_alu,eq,ev,Option.bind_some]
    exact Data.put_of_fits hv
  | load d a =>
    cases he
    have hv := h.temp (off+x.regs a)
    refine ⟨_,_,h.address room hx a,?_,hv.set d (x.mem (x.regs a)),
      (Frame.temp ..).trans (Frame.set ..)⟩
    rw [finish,Op.eval_load,Data.set_regs,Function.update_self,Data.set_mem,h.mem _ (hx.1 a)]
  | store a s =>
    cases he
    have hv := h.temp (off+x.regs a)
    refine ⟨_,_,h.address room hx a,?_,hv.write (x.regs a) (x.regs s),
      (Frame.temp ..).trans (Frame.write _ _ _ (hx.1 a) _)⟩
    rw [finish,Op.eval_store,hv.regs,Data.set_regs,Function.update_self]

end DFVS.Flat.Link
