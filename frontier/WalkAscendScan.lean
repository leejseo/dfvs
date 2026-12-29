import WalkISAMotion
import TicketLocate
import WalkRepeat

/-! # Recovering the next visit level from a right endpoint -/
namespace DFVS.Flat.WalkISA.Ascend
open Cslib.WordRAM Finset
open Link (Arg Segment At)
open TicketPatch (R)
open TicketQuery (Record locator locate_query locator_good)
variable {h b i j k a c w t : ℕ} {p : Profile h b} {cur : Cursor} {y z x : Data R}

def Holds (y : Data R) : Cursor → Prop
  | .direct i c => y.regs 288 = i ∧ y.regs 289 = c ∧ y.regs 290 = 0
  | .seek c => y.regs 289 = c ∧ y.regs 290 = 1

def edge (p : Profile h b) (i c : ℕ) := stop p.H p.r i (locate p.H p.r i c)

theorem legal (ha : a ∈ starts p.H p.r i) : stop p.H p.r i a ∈ Icc 1 p.H :=
  mem_Icc.mpr ⟨(mem_starts.mp ha).1.trans (stop_bounds ha).1,(stop_bounds ha).2⟩

theorem left (ha : a ∈ starts p.H p.r i) :
    locate p.H p.r i (stop p.H p.r i a) = a :=
  (interval_unique p.r i (legal ha)).unique (locate_spec (legal ha))
    ⟨ha,mem_Icc.mpr ⟨(stop_bounds ha).1,le_rfl⟩⟩

theorem lower (ha : a ∈ starts p.H p.r i) (hj : j ≤ i) :
    edge p j (stop p.H p.r i a) = stop p.H p.r i a := by
  obtain ⟨hs,hc⟩ := locate_spec (i:=j) (r:=p.r) (legal ha)
  obtain ⟨hl,hr⟩ := mem_Icc.mp hc
  refine le_antisymm (interval_nested hj ha hs (mem_Icc.mpr ⟨?_,hl⟩)) hr
  by_contra! h
  exact (stop_lt hs (starts_nested hj ha) h).not_ge ((stop_bounds ha).1.trans hr)

theorem above (ha : a ∈ starts p.H p.r i) (e : Entry p i (stop p.H p.r i a)
    (.seek (stop p.H p.r i a))) :
    i < levels p.H ∧ stop p.H p.r i a < edge p (i+1) (stop p.H p.r i a) := by
  cases e with
  | seek hi k hk lo lt =>
    have he : locate p.H p.r (i+1) (stop p.H p.r i a) = k :=
      (interval_unique p.r _ (legal ha)).unique (locate_spec (legal ha))
        ⟨hk,mem_Icc.mpr ⟨lo,lt.le⟩⟩
    exact ⟨hi,by rw [edge,he]; exact lt⟩

def tickArgs : List (Arg R) := [.const 262 1,.bin .add 260 260 262]

def tick := (Segment.assignments tickArgs).seq locator
def scan := Segment.repeatUntil (.lt 289 277) tick

theorem tick_good : tick.Good := (Segment.assignments_good _).seq locator_good
theorem scan_good : scan.Good := Segment.Good.repeatUntil _ tick_good

structure Kept (y z : Data R) : Prop where
  mem : z.mem = y.mem
  regs : ∀ i : Fin R, i.val < 260 ∨ 291 < i.val → z.regs i = y.regs i

theorem Kept.refl (y : Data R) : Kept y y := ⟨rfl,fun _ _ => rfl⟩

theorem Kept.trans (a : Kept y z) (b : Kept z x) : Kept y x :=
  ⟨b.mem.trans a.mem,fun i hi => (b.regs i hi).trans (a.regs _ hi)⟩

theorem Kept.next (g : Kept y z) (f : Record p w y) : Record p w z :=
  f.frame g.mem fun _ hi => g.regs _ (.inl (by omega))

theorem assign {args : List (Arg R)} (h : ∀ a ∈ args, 260 ≤ a.dest.val ∧ a.dest.val ≤ 291) :
    Kept y (Arg.eval y args) := by
  refine ⟨Arg.mem ..,?_⟩
  intro i hi
  apply Arg.away
  rintro a ha rfl
  have := h a ha
  omega

theorem kept_live (h : TicketQuery.Live w b y z t) : Kept y z :=
  ⟨h.mem,fun i hi => h.frame i (by omega)⟩

theorem run_tick (f : Record p w y) (hy : y.Bounded w)
    (jv : y.regs 260 = j) (cv : y.regs 261 = c) (hj : j < levels p.H)
    (hc : c ∈ Icc 1 p.H) :
    ∃ z n, tick.RunsTo w y z n ∧ n ≤ 102*(h+1) ∧ Kept y z ∧ z.regs 260 = j+1 ∧
      z.regs 261 = c ∧ z.regs 289 = y.regs 289 ∧ z.regs 277 = edge p (j+1) c := by
  have up := hy.1 110
  rw [f.levels_eq] at up
  have ok : Arg.Safe w y tickArgs := by
    simp [tickArgs,Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,Function.update,jv]
    exact ⟨up.of_le (by omega),up.of_le hj⟩
  have first := Segment.assign ok
  have live : Kept y (Arg.eval y tickArgs) := assign (by simp [tickArgs,Arg.dest]; decide)
  have bound := (first (At.whole _)).bounded hy
  have next : (Arg.eval y tickArgs).regs 260 = j+1 := congrArg (·+1) jv
  obtain ⟨z,n,r,g,_,v⟩ := locate_query (live.next f) bound next (j:=c) cv hj hc
  refine ⟨z,_,first.seq r,?_,live.trans (kept_live g),
    (g.frame _ (by decide)).trans next,(g.frame _ (by decide)).trans cv,
    g.frame _ (by decide),v⟩
  change 2+n ≤ _
  have := g.time
  omega

theorem run_scan (f : Record p w y) (hy : y.Bounded w)
    (jv : y.regs 260 = j) (cv : y.regs 261 = c) (ce : y.regs 289 = c)
    (stop : y.regs 277 = c)
    (hc : c ∈ Icc 1 p.H) (hi : j+k < levels p.H)
    (eq : ∀ r ≤ j+k, edge p r c = c) (lt : c < edge p (j+k+1) c) :
    ∃ z n, scan.RunsTo w y z n ∧ n ≤ 104*((k+1)*(h+1))+1 ∧ Kept y z ∧
      z.regs 260 = j+k+1 ∧ z.regs 289 = c := by
  induction k generalizing j y with
  | zero =>
    obtain ⟨z,n,r,le,g,u,_,v,d⟩ := run_tick f hy jv cv hi hc
    have l : (Cond.lt 289 277).Holds z := by
      change z.regs 289 < z.regs 277
      rw [v,ce,d]; exact lt
    have off : ¬(Cond.lt 289 277).Holds y := by
      change ¬ y.regs 289 < y.regs 277
      rw [ce,stop]; omega
    exact ⟨_,_,r.again off (.stop tick l),by omega,g,u,v.trans ce⟩
  | succ k ih =>
    obtain ⟨z,n,r,le,g,u,b,v,d⟩ := run_tick f hy jv cv (by omega) hc
    rw [show j+(k+1) = j+1+k by omega] at eq lt hi ⊢
    have off : ¬(Cond.lt 289 277).Holds y := by
      change ¬ y.regs 289 < y.regs 277
      rw [ce,stop]; omega
    obtain ⟨x,m,l,lg,gl,e,ex⟩ := ih (g.next f) ((r (At.whole _)).bounded hy)
      u b (v.trans ce) (d.trans (eq _ (by omega))) hi eq lt
    refine ⟨_,_,r.again off l,?_,g.trans gl,e,ex⟩
    rw [Nat.succ_mul (k+1)]
    omega

end DFVS.Flat.WalkISA.Ascend
