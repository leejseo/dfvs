import BackMove

/-! # The ticket budget on each reverse visit -/
namespace DFVS.Flat.Back
open Cslib.WordRAM
open Link (Arg Segment At)
open Relocate (Code)
open Slots (width Words)
open Induce (Mem)
open WorkMemory (pair)
open Indexed (Mask oracleFree)
open Restoration (other flag Frames bank unwind trials)
variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
    {q k h len i j pc t n K : ℕ} {key : V → ℕ} {v : V} {x y z : Data R}
    {M N T A : Mem} {X : Mask V} {Q : Code R} {F : Frames V}

def Uniform (n : ℕ) (F : Frames V) := ∀ e ∈ F, e.1.vs.length = n

omit [Fintype V] in
theorem uniform (d : Indexed.Data V) (L : List V) :
    Uniform d.vs.length (Isolate.frames d L) := by
  induction L generalizing d with
  | nil => simp [Uniform,Isolate.frames]
  | cons v L ih =>
    intro e he
    rw [Isolate.frames,List.mem_cons] at he
    rcases he with rfl|mem
    · rfl
    simpa [Isolate.next] using ih (Isolate.next d v) e mem

theorem credit (a : Restoration.Ascent q key j (i+1) F M T t)
    (hx : (unwind j F).1 = some X) (hd : d.Valid) (v : V) (bound : 2*j+1 ≤ K) :
    (d.card (Reinsert.enlarged d X v)).val+j ≤ K := by
  have l := ascent_limit a hx
  rw [Reinsert.enlarged,hd.materialize,hd.card,Indexed.read_cup,Indexed.read_single]
  have u := Finset.card_union_le ({v} : Finset V) (Indexed.read X)
  rw [Finset.card_singleton] at u
  omega

def resumed (pc : ℕ) (X : Option (Mask V)) := if X.isSome then pc else done pc

structure Result (q k n len j i h K : ℕ) (X : Option (Mask V)) (x : Data R) : Prop where
  info : Info x q k n len
  trial : x.regs 54 = j
  globalK : x.regs 51 = K
  reply : x.regs 47 = Accumulator.flag X
  cursor : X.isSome = true → Cursor x q k n len j i h

def startAt (pc : ℕ) := workerSite (pc+3)

set_option maxRecDepth 8000 in
omit [Fintype V] [DecidableEq V] in
theorem restart {o : Option (Mask V)} (p : Loop Q pc) (c : Cursor x q k n len j i h)
    (hq : 0 < q) (b : x.regs 47 = Accumulator.flag o) (u : x.regs 51 = K) :
    ∃ z m, Runs (width q+1) Q ⟨after pc,x⟩ ⟨resumed (V:=V) pc o,z⟩ m ∧
      z.mem = x.mem ∧ Result q k n len j i (other q h) K o z ∧ m ≤ 4 := by
  cases o with
  | none => exact ⟨x,1,abort p c.toInfo b _,rfl,⟨c.toInfo,c.trial,u,b,by simp⟩,by decide⟩
  | some _ =>
    obtain ⟨y,r,a,m,f,e⟩ := forward p c hq b
    exact ⟨_,_,r,m,⟨a.toInfo,a.trial,e.trans u,f,fun _ => a⟩,le_rfl⟩

end DFVS.Flat.Back
