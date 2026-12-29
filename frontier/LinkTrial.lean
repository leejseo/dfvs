import LinkChoice
import GuessWork

/-! # Calling convention of a restoration guess -/
namespace DFVS.Flat.LinkTrial
open Cslib.WordRAM
open Link (Arg Segment Layout)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
variable {V : Type} {d : Indexed.Data V} {q i j g w r n v : ℕ} {M N A : Mem}
    {y z u : Data 48} {s t : State r} {P : Program .standard r}
    {args : List (Arg 48)} {out : Fin 48} {L : Layout r 48}

structure Header (y : Data 48) (d : Indexed.Data V) (q i g j : ℕ) : Prop where
  cap : y.regs 21 = q
  verts : y.regs 22 = d.vs.length
  arcs : y.regs 23 = d.es.length
  src : y.regs 24 = i
  bits : y.regs 25 = width q
  mask : y.regs 26 = g
  budget : y.regs 27 = j
  result : y.regs 28 = 5*q
  diag : y.regs 29 = 8*q
  stop : y.regs 30 = 8*q+2*d.vs.length

def saved (r : Fin 48) := 21 ≤ r.val ∧ r.val ≤ 30 ∨ 38 ≤ r.val

instance (r : Fin 48) : Decidable (saved r) := by unfold saved; infer_instance

def Keeps (y z : Data 48) := ∀ r : Fin 48, saved r → z.regs r = y.regs r

theorem Keeps.refl (y : Data 48) : Keeps y y := fun _ _ => rfl

theorem Keeps.trans (h : Keeps y z) (f : Keeps z u) : Keeps y u :=
  fun r hr => (f r hr).trans (h r hr)

theorem Header.frame (h : Header y d q i g j) (k : Keeps y z) : Header z d q i g j :=
  ⟨(k 21 (by decide)).trans h.cap,(k 22 (by decide)).trans h.verts,
    (k 23 (by decide)).trans h.arcs,(k 24 (by decide)).trans h.src,
    (k 25 (by decide)).trans h.bits,(k 26 (by decide)).trans h.mask,
    (k 27 (by decide)).trans h.budget,(k 28 (by decide)).trans h.result,
    (k 29 (by decide)).trans h.diag,(k 30 (by decide)).trans h.stop⟩

theorem frame {x : Data r} {off : ℕ} (h : Link.Return L args out w off y x v z)
    (ho : ¬saved out) (ht : ¬saved L.temp) (hr : ∀ i, ¬saved (L.reg i))
    (ha : ∀ a ∈ args, ¬saved a.dest) : Keeps y z := by
  intro j hj
  exact h.away j (fun e => ho (e ▸ hj)) (fun e => ht (e ▸ hj))
    (fun i e => hr i (e ▸ hj)) (fun a m e => ha a m (e ▸ hj))

theorem lower {x : Data r} (h : Link.Return L args out w 0 y x v z)
    (hm : y.mem = pair w M A) (hx : x.mem = N) : z.mem = pair w N A := by
  funext a
  by_cases lt : Fits w a
  · rw [WorkMemory.low lt,← hx]
    simpa only [Nat.zero_add] using h.words a lt
  rw [h.mem a (.inr (by unfold Fits at lt; omega)),hm]
  simp only [pair,if_neg (show ¬ a < 2^w from lt)]

theorem word {x : Data r} (h : Link.Return L args out w 0 y x v z)
    (a : Fin r) (e : L.reg a ≠ out) : z.regs (L.reg a) = x.regs a := by
  obtain ⟨_,hv,_,_,rfl⟩ := h.data
  simp [e,hv.regs]

def prepare : List (Arg 48) := [
  .const 28 5,.bin .mul 28 28 21,.const 29 8,.bin .mul 29 29 21,
  .bin .add 30 22 22,.bin .add 30 29 30]

structure Input (y : Data 48) (d : Indexed.Data V) (q i g j : ℕ) : Prop where
  cap : y.regs 21 = q
  verts : y.regs 22 = d.vs.length
  arcs : y.regs 23 = d.es.length
  src : y.regs 24 = i
  bits : y.regs 25 = width q
  mask : y.regs 26 = g
  budget : y.regs 27 = j

theorem setup (h : Input y d q i g j) (hv : d.vol ≤ q) :
    (Segment.assignments prepare).RunsTo (width q+1) y (Arg.eval y prepare) 6 ∧
    Header (Arg.eval y prepare) d q i g j ∧
    ∀ r : Fin 48, 38 ≤ r.val → (Arg.eval y prepare).regs r = y.regs r := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have bound := (WorkTransfer.room hq).mono (Nat.le_succ _)
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe (width q+1) y prepare := by
    simp [Arg.Safe,Arg.safe,Arg.value,prepare,Arg.assign,Arg.dest,Function.update,h.cap,h.verts]
    all_goals repeat' first | constructor | exact bound.of_le (by omega)
  refine ⟨Segment.assign ok,⟨h.cap,h.verts,h.arcs,h.src,h.bits,h.mask,h.budget,?_,?_,?_⟩,?_⟩
  · simp [Arg.eval,Arg.assign,Arg.value,Arg.dest,prepare,Function.update,h.cap]
  · simp [Arg.eval,Arg.assign,Arg.value,Arg.dest,prepare,Function.update,h.cap]
  · simp [Arg.eval,Arg.assign,Arg.value,Arg.dest,prepare,Function.update,h.cap,h.verts]; omega
  · intro r hr
    apply Arg.away
    simp [prepare,Arg.dest]
    omega

end DFVS.Flat.LinkTrial
