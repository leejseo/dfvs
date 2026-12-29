import TicketBridge

/-! # Entering the ticket scheduler from the trial registers -/
namespace DFVS.Flat.TicketPatch
open Cslib.WordRAM Link
open Induce (Mem)
open Slots (width Words)

def arg (j : Fin 231) : Relocate.Arg 65 :=
  match j.val with
  | 5 => .lit 1
  | 6 | 8 | 9 => .lit 2
  | 7 | 13 => .lit 4
  | 11 => .reg 33
  | 12 => .reg 32
  | 18 => .lit 3
  | 19 => .lit 16
  | 102 => .reg 64
  | _ => .lit 0

def init : Segment R :=
  ⟨231,fun _ => Relocate.setup (n := 65) (m := 231) arg,fun _ => Relocate.len arg⟩

def addresses : List (Arg R) := [
  .const 64 0, .const 166 4, .const 67 1, .bin .add 68 167 67, .bin .add 68 68 67, .bin .mul 68 166 68,
  .const 166 3, .bin .add 166 25 166, .bin .sub 68 68 166, .bin .add 166 166 68,
  .bin .shiftLeft 166 67 166, .bin .add 67 33 67,
  .bin .mul 68 67 67, .bin .mul 67 67 68, .const 68 16,
  .bin .mul 67 68 67, .const 68 4, .bin .add 67 68 67,
  .bin .add 67 166 67]

def setup := init.seq (Segment.assignments addresses)

def block (A : Segment R) := setup.seq (body A)

theorem size (A : Segment R) : (block A).size = 1371+A.size := by
  change 231+19+(1110+(2+(6+(A.size+3)))) = _
  omega

theorem setup_fixed {n m : ℕ} (arg : Fin m → Relocate.Arg n) : Fixed (Relocate.setup arg) := by
  unfold Relocate.setup
  constructor
  · intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    cases he : arg i <;> simp [Relocate.Arg.toCmd,Instr.IsRandFree]
  rintro ⟨f,hf,hread⟩
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
  cases he : arg i <;> simp [he,Relocate.Arg.toCmd,Instr.ReadsWidth,Op.ReadsWidth] at hread

theorem init_good : init.Good := fun _ => setup_fixed arg

theorem block_good {A : Segment R} (ha : A.Good) : (block A).Good :=
  (init_good.seq (Segment.assignments_good _)).seq (good ha)

variable {V : Type} {H : Indexed.Data V}
  {q K h b w t : ℕ} {F : Reg} {y : Data R} {T B D : Mem}

abbrev First := Fin 65 → ℕ
def top (y : Data R) : First := fun i => y.regs (Fin.castAdd 231 i)
def low (f : First) : Reg := fun i => f (Fin.castAdd 1 i)
variable {f : First}

def primed (F : First) (M : Mem) :=
  Relocate.pair F (fun i => (arg i).read F) M

theorem primed_eq (y : Data R) :
    Relocate.pair (top y) (fun j : Fin 231 => y.regs (Fin.natAdd 65 j)) y.mem = y := by
  refine Data.ext ?_ rfl
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [Relocate.pair,Fin.append_left,top]
  · intro j
    simp only [Relocate.pair,Fin.append_right]

set_option maxHeartbeats 600000 in
theorem init_run (hw : TicketLoop.width h b ≤ t) (ht : t ≤ w)
    (head : Header q h b H (low f)) (p : top y = f) (hk : Fits w (f 64)) :
    init.RunsTo w y (primed f y.mem) 231 := by
  have bound := TicketBoot.bounded (h := h) (b := b) (M := fun _ => 0)
    (fun _ => fits_zero w) (hw.trans ht)
  have hh : Fits w (f 33) := by change Fits w (low f 33); rw [head.count]; exact bound.1 7
  have hb : Fits w (f 32) := by change Fits w (low f 32); rw [head.budget]; exact bound.1 8
  have big : Fits w 16 := bound.1 15
  have all : ∀ i, Fits w ((arg i).read f) := by
    intro i
    unfold arg
    split <;> first | exact hh | exact hb | exact hk | apply big.of_le; simp [Relocate.Arg.read]
  intro Q pc code
  have ready : Relocate.At Q pc (Relocate.setup (n := 65) (m := 231) arg) := fun _ _ e => code e
  have go := Relocate.setup_run ready f (fun j => y.regs (Fin.natAdd 65 j))
    _ y.mem (fun _ => rfl) all
  rw [← p,primed_eq] at go
  subst f
  exact go

theorem slot (i : Fin 65) : (primed f T).regs (Fin.castAdd 231 i) = f i :=
  by simp only [primed,Relocate.pair,Fin.append_left]

set_option maxHeartbeats 2000000 in
theorem regs (head : Header q h b H (low f)) (M D : Mem) :
    ∀ i, (primed f M).regs (layout.reg i) = (TicketMachine.start h b D).data.regs i := by
  intro i
  fin_cases i <;> first | rfl | exact head.count | exact head.budget

set_option maxHeartbeats 700000 in
theorem addr (room : base q K+2^t ≤ 2^w) (hw : TicketLoop.width h b ≤ t)
    (head : Header q h b H (low f)) (hk : f 64 = K) (M : Mem) :
    let y := primed f M
    let z := Arg.eval y addresses
    Arg.Safe w y addresses ∧ z.regs 166 = base q K ∧ z.regs 67 = base q K + TicketLoop.data 0 h := by
  have he : TicketLoop.data 0 h = 4+16*((h+1)*((h+1)*(h+1))) := by
    unfold TicketLoop.data TicketLoop.cells
    ring
  have hq : width q+3+(4*(K+1+1)-(width q+3)) = localWidth q K+1 := by unfold localWidth; omega
  have top := (ParsedLoop.room h b).mono hw
  have hf : Fits t (TicketLoop.data 0 h) :=
    top.of_le (by unfold ParsedLoop.limit TicketLoop.top; omega)
  rw [he] at hf
  have hw' := hf.mono (widen room)
  have h0 := address room (fits_zero t)
  rw [Nat.add_zero] at h0
  have h1 := address room hf
  have big : Fits w 16 := (TicketBoot.bounded (h := h) (b := b) (M := fun _ => 0)
    (fun _ => fits_zero w) (hw.trans (widen room))).1 15
  have a : Fits w ((h+1)*((h+1)*(h+1))) :=
    hw'.of_le ((Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans (Nat.le_add_left _ _))
  have c := a.of_le (Nat.le_mul_of_pos_left ((h+1)*(h+1)) (Nat.succ_pos h))
  have d := c.of_le (Nat.le_mul_of_pos_left (h+1) (Nat.succ_pos h))
  have h25 : (primed f M).regs 25 = width q := (slot 25).trans head.wordSize
  have h167 : (primed f M).regs 167 = K := hk
  have h33 : (primed f M).regs 33 = h := (slot 33).trans head.count
  have bound : Fits w (localWidth q K+1) := h0.of_le Nat.lt_two_pow_self.le
  have pow : 2^(localWidth q K+1) = base q K := rfl
  simp [Arg.Safe,Arg.safe,Arg.assign,Arg.value,Arg.eval,Arg.dest,addresses,
    Function.update,h25,h167,h33,he,hq,Nat.one_shiftLeft,pow]
  all_goals repeat' constructor
  all_goals first | assumption | exact hw'.of_le (Nat.le_add_left _ _) | (apply bound.of_le; unfold localWidth; omega)

theorem clean (f : First) (M : Mem) (i : Fin R) (hi : 168 ≤ i.val) :
    (primed f M).regs i = 0 := by
  let j : Fin 231 := ⟨i.val-65,by have : i.val < 296 := i.isLt; omega⟩
  have e : i = Fin.natAdd 65 j := Fin.ext (by change i.val = 65+(i.val-65); omega)
  have hj : 103 ≤ j.val := by unfold j; simp; omega
  rw [e]
  simp only [primed,Relocate.pair,Fin.append_right]
  unfold arg
  split <;> first | rfl | omega

theorem launch (room : base q K+2^t ≤ 2^w) (hw : TicketLoop.width h b ≤ t)
    (head : Header q h b H (front y)) (hk : y.regs 64 = K) (mem : y.mem = joint q K T B D) :
    ∃ z, setup.RunsTo w y z 250 ∧
      Window (V := V) q K h T (front y) (B,none) (TicketMachine.start h b D) z := by
  let f := top y
  have hdr : Header q h b H (low f) := head
  have fit : Fits w K := by
    have h0 := address room (fits_zero t)
    rw [Nat.add_zero] at h0
    exact (h0.of_le (show localWidth q K+1 ≤ base q K from Nat.lt_two_pow_self.le)).of_le
      (by unfold localWidth; omega)
  obtain ⟨safe,ba,ptr⟩ := addr room hw hdr hk y.mem
  have go := init_run hw (widen room) hdr rfl (show Fits w (f 64) from by change Fits w (y.regs 64); rw [hk]; exact fit)
  have same (i : Fin R) (h : i.val ≠ 166) (a : i.val ≠ 67) (b : i.val ≠ 68) (c : i.val ≠ 64) :
      (Arg.eval (primed f y.mem) addresses).regs i = (primed f y.mem).regs i := by
    apply Arg.away
    have ha : i ≠ 67 := fun e => a (congrArg Fin.val e)
    have hb : i ≠ 68 := fun e => b (congrArg Fin.val e)
    have hc : i ≠ 166 := fun e => h (congrArg Fin.val e)
    have hd : i ≠ 64 := fun e => c (congrArg Fin.val e)
    simp [addresses,Arg.dest,ha,hb,hc,hd]
  refine ⟨_,go.seq (Segment.assign safe),?_,?_,ptr,?_,ba,?_,?_⟩
  · intro i hi
    rw [same _ (by omega) (by omega) (by omega) (by omega)]
    exact slot ⟨i.val,by omega⟩
  · simp [Arg.eval,Arg.assign,Arg.dest,Arg.value,addresses,Function.update,LinkTrial.bit]
  · intro i
    have : i.val < 97 := i.isLt
    refine (same _ ?_ ?_ ?_ ?_).trans (regs hdr y.mem D i)
    all_goals simp only [layout]; omega
  · rw [Arg.mem]
    exact mem
  · intro i hi
    rw [same _ (by omega) (by omega) (by omega) (by omega)]
    exact clean f y.mem i hi

end DFVS.Flat.TicketPatch
