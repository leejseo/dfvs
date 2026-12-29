import RecSolve
import TicketBack
import BackAPI

/-! # Entering the restoration worker from a recursive frame -/
namespace DFVS.Flat.RecAttach
open Cslib.WordRAM
open Link (Segment Arg At Fixed)
open Slots (Words width)
open Induce (Mem)
open RecRAM (upper K bits digits Image Entry response)
open WorkMemory (pair)
open Indexed (Mask oracleFree)

variable {q b k j f n c site pc : ℕ} {B C D T N : Mem}
  {x : Data 48} {y z : Data 345} {a : Segment 64} {G : Segment 296}
  {Q : Program .standard 345} {V : Type} {key : V → ℕ} {d : Indexed.Data V} {W : Mask V}

def low (i : Fin 64) : Fin 345 := Fin.castAdd 281 i

def wipe (L : List (Fin 64)) : List (Arg 345) := L.map (fun i => .const (low i) 0)

theorem wipe_safe (L : List (Fin 64)) (y : Data 345) (w : ℕ) : Arg.Safe w y (wipe L) := by
  induction L generalizing y with
  | nil => trivial
  | cons i L ih => exact ⟨fits_zero _,ih _⟩

theorem wipe_zero (L : List (Fin 64)) (y : Data 345) (r : Fin 64) (hr : r ∈ L) :
    (Arg.eval y (wipe L)).regs (low r) = 0 := by
  induction L generalizing y with
  | nil => contradiction
  | cons i L ih =>
    change (Arg.eval (y.set (low i) 0) (wipe L)).regs (low r) = _
    by_cases h : r ∈ L
    · exact ih _ h
    obtain rfl := (List.mem_cons.mp hr).resolve_right h
    rw [Arg.away]
    · simp
    intro a ha e
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact h ((show j = r from Fin.ext (congrArg (fun k : Fin 345 => k.val) e.symm)) ▸ hj)

def args : List (Arg 345) := [
  .copy 46 (upper 29),.copy 48 (upper 27),.copy 49 (upper 26),.copy 50 (upper 28),
  .bin .add 51 344 344,.const 52 1,.bin .add 51 51 52,.copy 52 (upper 32)]

def init : Segment 345 :=
  (Segment.assignments (wipe (List.finRange 64))).seq (Segment.assignments args)

theorem init_good : init.Good :=
  (Segment.assignments_good _).seq (Segment.assignments_good _)

theorem init_size : init.size = 72 := by
  change (wipe _).length + 8 = 72
  rw [wipe,List.length_map,List.length_finRange]

private theorem far {y : Data 345} {L : List (Arg 345)}
    (h : ∀ a ∈ L, a.dest.val < 64) (r : Fin 345) (hr : 64 ≤ r.val) :
    (Arg.eval y L).regs r = y.regs r :=
  Arg.away _ _ _ fun a ha e => by rw [e] at hr; exact (h a ha).not_ge hr

theorem cleared (im : Image q b x B D y) (w : ℕ) :
    ∃ z, (Segment.assignments (wipe (List.finRange 64))).RunsTo w y z 64 ∧
      Image q b x B D z ∧ ∀ i : Fin 64, z.regs (low i) = 0 := by
  have h := Segment.assign (wipe_safe (List.finRange 64) y w)
  rw [show (wipe (List.finRange 64)).length = 64 by rw [wipe,List.length_map,List.length_finRange]] at h
  have inside : ∀ a ∈ wipe (List.finRange 64), a.dest.val < 64 := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact i.isLt
  exact ⟨_,h,⟨fun i => (far inside _ (by unfold upper; simp; omega)).trans (im.regs i),
    (far inside _ (by decide)).trans im.root,(Arg.mem ..).trans im.mem,im.graph,im.digit⟩,
    fun i => wipe_zero _ _ _ (List.mem_finRange i)⟩

theorem args_image (im : Image q b x B D y) : Image q b x B D (Arg.eval y args) := by
  have inside : ∀ a ∈ args, a.dest.val < 64 := by
    simp [args,Arg.dest]
  exact ⟨fun i => (far inside _ (by unfold upper; simp; omega)).trans (im.regs i),
    (far inside _ (by decide)).trans im.root,(Arg.mem ..).trans im.mem,im.graph,im.digit⟩

def small (y : Data 345) (M B : Mem) (q : ℕ) : Data 64 :=
  ⟨fun i => y.regs (low i),pair (width q) M B⟩

set_option maxHeartbeats 800000 in
theorem arguments (im : Image q b x B D y) (hv : d.vol ≤ q)
    (hk : k ≤ b) (hb : b ≤ q) (e : Entry q j f k key d x)
    (clean : ∀ i : Fin 64, y.regs (low i) = 0) :
    let s := small (Arg.eval y args) x.mem B q
    (Segment.assignments args).RunsTo (bits q b) y (Arg.eval y args) 8 ∧
    Back.Input s q k d.vs.length d.es.length (K b) ∧ s.Bounded (width q+1) := by
  intro s
  unfold Indexed.Data.vol at hv
  have hi := Pivot.room (show 0 < q by omega)
  have big := hi.mono ((Nat.le_add_right _ _).trans (RecRAM.bits_le q b))
  have ok : Arg.Safe (bits q b) y args := by
    simp [args,Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,Function.update,im.root]
    exact ⟨big.of_le (by omega),big.of_le (by omega),big.of_le (by omega)⟩
  have h : Back.Input s q k d.vs.length d.es.length (K b) := by
    refine ⟨(im.regs _).trans e.volume,(im.regs _).trans e.budget,(im.regs _).trans e.n,?_,
      (im.regs _).trans e.bits,(im.regs _).trans e.m⟩
    change y.regs 344 + y.regs 344 + 1 = _
    rw [im.root,K,two_mul]
  refine ⟨Segment.assign ok,h,?_,WorkMemory.widen (WorkMemory.words e.words im.graph)⟩
  intro i
  have small := hi.mono (Nat.le_succ _)
  by_cases he : i = 46 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52
  · rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h.arcs]; exact small.of_le (by omega)
    · rw [h.cap]; exact small.of_le (by omega)
    · rw [h.budget]; exact small.of_le (by omega)
    · rw [h.count]; exact small.of_le (by omega)
    · rw [h.globalK,K]; exact small.of_le (by omega)
    rw [h.bits]; exact (fits_self _).mono (by omega)
  change Fits _ ((Arg.eval y args).regs (low i))
  rw [Arg.away,clean]
  · exact fits_zero _
  simp only [args,List.mem_cons,List.not_mem_nil,or_false]
  intro a ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals intro heq; have := congrArg Fin.val heq; simp [Arg.dest,low] at this; omega

theorem start (im : Image q b x B D y) (hv : d.vol ≤ q) (hk : k ≤ b) (hb : b ≤ q)
    (e : Entry q j f k key d x) :
    ∃ z, init.RunsTo (bits q b) y z 72 ∧ Image q b x B D z ∧
      Back.Input (small z x.mem B q) q k d.vs.length d.es.length (K b) ∧
      (small z x.mem B q).Bounded (width q+1) := by
  obtain ⟨u,r,a,clean⟩ := cleared im (bits q b)
  obtain ⟨t,i,v⟩ := arguments a hv hk hb e clean
  exact ⟨_,r.seq t,args_image a,i,v⟩

end DFVS.Flat.RecAttach
