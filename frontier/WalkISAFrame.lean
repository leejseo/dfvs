import WalkISAGate

/-! # Composable subroutines for a ticket on a resident graph -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open Link (Arg Segment)
open Slots (width Words)
open ResidentISA (Header Keep worker worker_good)
open Indexed (Mask)
open LinkGate (Addr low high)
open Induce (Mem)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ}
    {A B : Segment 108} {M N P : Mem} {w q t u : ℕ} {x y z : Data 108} {X : Mask V}

structure Run (A : Segment 108) (w : ℕ) (y z : Data 108) (t : ℕ) : Prop where
  trace : A.RunsTo w y z t
  frame : Keep y z

theorem Run.seq (g : Run A w x y t) (f : Run B w y z u) :
    Run (A.seq B) w x z (t+u) := ⟨g.trace.seq f.trace,g.frame.trans f.frame⟩

theorem Run.bounded (g : Run A w y z t) (h : y.Bounded w) : z.Bounded w :=
  (g.trace (Link.At.whole (A.code 0))).bounded h

def On (A : Segment 108) (q : ℕ) (d : Indexed.Data V) (M N : Mem) (t : ℕ) :=
  ∀ ⦃y w⦄, Header y d q → width q ≤ w → y.Bounded w → y.mem = M →
    ∃ z, Run A w y z t ∧ z.mem = N

theorem On.seq (l : On A q d M P t) (r : On B q d P N u) : On (A.seq B) q d M N (t+u) := by
  intro y w s hw hy eq
  obtain ⟨x,g,m⟩ := l s hw hy eq
  obtain ⟨z,f,n⟩ := r (s.frame g.frame) hw (g.bounded hy) m
  exact ⟨z,g.seq f,n⟩

theorem employ {A : Segment 48} (ha : A.Good) (hv : d.vol ≤ q)
    (action : ∀ y, LinkBanks.Loc y d q 0 0 → y.mem = M →
      ∃ z, A.RunsTo (width q) y z t ∧ z.mem = N) :
    On (worker 96 A) q d M N (24+2*t) := by
  intro y w s hw hy eq
  obtain ⟨ok,h⟩ := s.init hv hw rfl s.arcs
  obtain ⟨x,g,m⟩ := action _ h eq
  obtain ⟨z,r,l,f,_⟩ := ResidentISA.worker_run ha ok hw hy g
  exact ⟨z,⟨r,f⟩,l.trans m⟩

def copy (a b : Addr) := worker 96 (LinkProject.copy a b)

theorem copy_good (a b : Addr) : (copy a b).Good :=
  worker_good _ (LinkProject.copy_good a b)

def transfer (d : Indexed.Data V) := 24+2*LinkProject.copyTime d

theorem move (hv : d.vol ≤ q) (hm : Words (width q) M)
    (a b : Addr) (ha : a.atQ q+q ≤ Pivot.base q + 180*q)
    (hb : b.atQ q+q ≤ Pivot.base q + 180*q)
    (e : WalkState.Moved q M N key d X (a.atQ q) (b.atQ q)) :
    On (copy a b) q d M N (transfer d) := by
  apply employ (LinkProject.copy_good a b) hv
  intro y k eq
  subst M
  obtain ⟨z,g,_,_,m⟩ := LinkProject.scatter k hv hm ha hb e.trace
  exact ⟨z,g,m⟩

def prime := worker 96 clear
def primeTime (d : Indexed.Data V) := 24+2*(10+(9+2*SccReset.cost d))

theorem prime_good : prime.Good := worker_good _ clear_good

theorem reset (hv : d.vol ≤ q) (hm : Words (width q) M)
    (e : SccReset.Cleared (width q) q (14*q) M N key d) :
    On prime q d M N (primeTime d) := by
  apply employ clear_good hv
  intro y k eq
  subst M
  obtain ⟨z,g,_,m⟩ := clear_run k hv hm e
  exact ⟨z,g,m⟩

def gate (g : Gates.Gate) (a b c : Addr) := worker 96 (LinkGate.compute g a b c)
def gateTime (d : Indexed.Data V) (g : Gates.Gate) := 24+2*LinkGate.cost d g

theorem gate_good (g : Gates.Gate) (a b c : Addr) : (gate g a b c).Good :=
  worker_good _ (LinkGate.good g a b c)

theorem mask [DecidableEq V] {g : Gates.Gate} {Y Z : Mask V}
    (hv : d.vol ≤ q) (hm : Words (width q) M)
    (a b c : Addr) (ha : a.atQ q + q ≤ c.atQ q) (hb : b.atQ q + q ≤ c.atQ q)
    (lo : 20*q ≤ c.atQ q) (hi : c.atQ q + q ≤ RegionStage.base q + 13*q)
    (e : Applied q key d M N g (a.atQ q) (b.atQ q) (c.atQ q) X Y Z) :
    On (gate g a b c) q d M N (gateTime d g) := by
  apply employ (LinkGate.good g a b c) hv
  intro y k eq
  subst M
  obtain ⟨z,r,_,m⟩ := gate_run k hv hm a b c ha hb lo hi e
  exact ⟨z,r,m⟩

end DFVS.Flat.WalkISA
