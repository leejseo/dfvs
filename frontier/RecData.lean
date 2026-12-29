import RecMove

/-! # The recursive ABI and explicit register spills -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (Words width BankAt GraphAt Space WritesIn Keep stride)
open LinkFlow (Keeps)
open Indexed (Mask Division)
open Induce (Writes Mem)

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {p : Division V}
  {q w j s t i f k : ℕ} {y z : Data 48}

structure Control (y : Data 48) (q j f : ℕ) : Prop where
  volume : y.regs 27 = q
  start : y.regs 30 = j
  fuel : y.regs 31 = f
  bits : y.regs 32 = width q
  high : y.regs 33 = 2*2^width q

structure Local (y : Data 48) (d : Indexed.Data V) (q j f k : ℕ) : Prop
    extends Control y q j f where
  budget : y.regs 26 = k
  n : y.regs 28 = d.vs.length
  m : y.regs 29 = d.es.length

structure Frame (y : Data 48) (d : Indexed.Data V) (q j f k : ℕ) (p : Division V) : Prop
    extends Local y d q j f k where
  zero : y.regs 34 = 0
  parent : y.regs 35 = j+8*q
  left : y.regs 36 = j+10*q
  right : y.regs 37 = j+12*q
  child : y.regs 40 = p.budget
  active : y.regs 43 = 8*q

theorem Local.frame (s : Local y d q j f k) (h : Keeps y z) : Local z d q j f k :=
  ⟨⟨(h 27 (by decide)).trans s.volume,(h 30 (by decide)).trans s.start,
    (h 31 (by decide)).trans s.fuel,(h 32 (by decide)).trans s.bits,
    (h 33 (by decide)).trans s.high⟩,(h 26 (by decide)).trans s.budget,
    (h 28 (by decide)).trans s.n,(h 29 (by decide)).trans s.m⟩

theorem Frame.frame (s : Frame y d q j f k p) (h : Keeps y z) : Frame z d q j f k p :=
  ⟨s.toLocal.frame h,(h 34 (by decide)).trans s.zero,(h 35 (by decide)).trans s.parent,
    (h 36 (by decide)).trans s.left,(h 37 (by decide)).trans s.right,
    (h 40 (by decide)).trans s.child,(h 43 (by decide)).trans s.active⟩

def initArgs : List (Arg 48) := [
  .const 34 0, .const 43 8, .bin .mul 43 43 27, .bin .add 35 30 43,
  .const 36 10, .bin .mul 36 36 27, .bin .add 36 30 36,
  .const 37 12, .bin .mul 37 37 27, .bin .add 37 30 37]

theorem initiate (h : Local y d q j f k) (hb : y.regs 40 = p.budget) (hs : Space w q j) :
    (Segment.assignments initArgs).RunsTo w y (Arg.eval y initArgs) 10 ∧
      Frame (Arg.eval y initArgs) d q j f k p := by
  have hi := hs.room
  have := hs.pos
  unfold stride at hi
  have ok : Arg.Safe w y initArgs := by
    simp [initArgs,Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,Function.update,h.volume,h.start]
    unfold Fits at *; omega
  refine ⟨Segment.assign ok,⟨⟨h.volume,h.start,h.fuel,h.bits,h.high⟩,h.budget,h.n,h.m⟩,rfl,?_,?_,?_,hb,?_⟩
  all_goals simp [initArgs,Arg.eval,Arg.value,Arg.assign,Arg.dest,Function.update,h.volume,h.start]

def put (r : Fin 48) : Segment 48 :=
  ⟨2,fun _ => [.op (.store 0 r),.op (.bin .add 0 0 1)],fun _ => rfl⟩

def spill : List (Fin 48) → Segment 48
  | [] => Segment.assignments []
  | r :: l => (put r).seq (spill l)

theorem spill_good (l : List (Fin 48)) : (spill l).Good := by
  induction l with
  | nil => exact Segment.assignments_good _
  | cons r l ih =>
    apply Segment.Good.seq _ ih
    intro pc
    simp [put,Link.Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,
      Instr.ReadsWidth,Op.ReadsWidth,Op.bin]

def stored (y : Data 48) (i : ℕ) (r : Fin 48) : Data 48 :=
  ⟨(y.set 0 (i+1)).regs,Function.update y.mem i (y.regs r)⟩

theorem put_run (h : y.regs 0 = i) (ho : y.regs 1 = 1) (hi : Fits w (i+1)) (r : Fin 48) :
    (put r).RunsTo w y (stored y i r) 2 := by
  intro Q pc code
  let u : Data 48 := ⟨y.regs,Function.update y.mem i (y.regs r)⟩
  have first : Next w Q ⟨pc,y⟩ ⟨pc+1,u⟩ :=
    step_op (s := ⟨pc,y⟩) (o := .store 0 r) code.cons.1 (by
      change some (Data.mk _ (Function.update y.mem (y.regs 0) (y.regs r))) = _
      rw [h])
  refine .head _ _ _ _ first (.single ?_)
  refine step_op (s := ⟨pc+1,u⟩) (o := .bin .add 0 0 1) code.cons.2.single ?_
  change Data.put w u 0 (y.regs 0+y.regs 1) = _
  rw [h,ho]
  exact Data.put_of_fits hi

theorem spill_run (l : List (Fin 48)) (hl : ∀ r ∈ l, 26 ≤ r.val)
    (h : y.regs 0 = i) (ho : y.regs 1 = 1) (hi : Fits w (i+l.length)) :
    ∃ z, (spill l).RunsTo w y z (2*l.length) ∧
      Keeps y z ∧ Writes y.mem i (l.map y.regs) z.mem := by
  induction l generalizing y i with
  | nil =>
    exact ⟨y,fun _ _ _ => .refl _,fun _ _ => rfl,Block.holdsList_nil _ _,fun _ _ => rfl⟩
  | cons r l ih =>
    have he : i+(r::l).length = i+1+l.length := by simp; omega
    rw [he] at hi
    let u := stored y i r
    have fr : Keeps y u := fun r hr => Function.update_of_ne (by omega : r ≠ 0) _ _
    have rest := fun v hv => hl v (List.mem_cons_of_mem _ hv)
    obtain ⟨z,run,fr',written⟩ := ih (i := i+1) (y := u) rest rfl ho hi
    have one : Writes y.mem i [y.regs r] u.mem := by
      constructor
      · exact Block.holdsList_cons_iff.mpr ⟨Function.update_self ..,Block.holdsList_nil _ _⟩
      intro j hj
      change j < i ∨ i+1 ≤ j at hj
      exact Function.update_of_ne (by omega) _ _
    have e : l.map y.regs = l.map u.regs := List.map_congr_left fun a ha => (fr _ (rest a ha)).symm
    rw [List.length_cons,show 2*(l.length+1) = 2+2*l.length by omega,List.map_cons,e]
    exact ⟨z,(put_run h ho (hi.of_le (by omega)) r).seq run,fr.trans fr',one.append written⟩

theorem save (l : List (Fin 48)) (xs : List ℕ)
    (hl : ∀ r ∈ l, 26 ≤ r.val) (he : l.map y.regs = xs)
    (h : y.regs 0 = i) (ho : y.regs 1 = 1) (hi : Fits w (i+l.length))
    (hw : Words w y.mem) (hx : ∀ a ∈ xs, Fits w a) :
    ∃ z, (spill l).RunsTo w y z (2*l.length) ∧
      Moved w y z i (i+l.length) ∧ Block.HoldsList i xs z.mem := by
  obtain ⟨z,run,keep,written⟩ := spill_run l hl h ho hi
  rw [he] at written
  have le : xs.length = l.length := by rw [← he,List.length_map]
  exact ⟨z,run,⟨keep,Slots.pack_fits hw written hx,fun z a => written.away z (by rwa [le])⟩,
    written.held⟩

end DFVS.Flat.RecRAM
