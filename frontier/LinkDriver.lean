import LinkPorts

/-! # A register bank for suspended controllers -/
namespace DFVS.Flat.LinkPorts
open Cslib.WordRAM
open Link (Arg Layout Segment At Linked loc Fixed)

variable {r R w W n u v i j pc ret : ℕ} {L : Layout r R} {P : Program .standard r}
  {Q : Program .standard R} {y z : Data R} {a b : Data r}

def high (off : ℕ) (h : off+r+2 ≤ R) : Layout r R where
  reg i := ⟨off+i.val,by omega⟩
  base := ⟨off+r,by omega⟩
  temp := ⟨off+r+1,by omega⟩
  inj := by intro x y e; have := congrArg Fin.val e; simp only at this; omega
  base_ne := by intro x e; have := congrArg Fin.val e; simp only at this; omega
  temp_ne := by intro x e; have := congrArg Fin.val e; simp only at this; omega
  sep := by intro e; have := congrArg Fin.val e; simp only at this; omega

structure Match (L : Layout r R) (x : Data r) (y : Data R) : Prop where
  regs : ∀ i, y.regs (L.reg i) = x.regs i
  base : y.regs L.base = 0
  mem : y.mem = x.mem

theorem Match.view (m : Match L a y) (w : ℕ) : Link.View L w 0 a y :=
  ⟨m.regs,m.base,fun _ _ => by rw [Nat.zero_add,m.mem]⟩

theorem Match.bounded (m : Match L a y) (h : y.Bounded w) : a.Bounded w :=
  ⟨fun i => m.regs i ▸ h.1 _,by rw [← m.mem]; exact h.2⟩

theorem move (l : Linked L pc ret P Q) (hp : ¬P.ReadsWidth) (hw : w ≤ W)
    (m : Match L a y) (hy : y.Bounded W) (go : Runs w P ⟨i,a⟩ ⟨j,b⟩ n) :
    ∃ z, Runs W Q ⟨loc pc i,y⟩ ⟨loc pc j,z⟩ (2*n) ∧
      Match L b z ∧ Link.Frame L W 0 y z := by
  have wide := Runs.mono_width hp go hw
  have ha := m.bounded hy
  obtain ⟨z,steps,x,fr⟩ := l.runs (W := W) (by simp) hp ha (m.view W) wide
  refine ⟨z,steps,⟨x.regs,x.base,?_⟩,fr⟩
  funext u
  simpa only [Nat.zero_add] using fr.full ha wide
    (fun v => by rw [Nat.zero_add,m.mem]) x u

theorem halt (l : Linked L pc ret P Q) (m : Match L a y)
    (last : step w P ⟨i,a⟩ = .halt v) (W : ℕ) :
    Runs W Q ⟨loc pc i,y⟩ ⟨ret,y.set L.temp v⟩ 2 :=
  l.halt (m.view w) last W

def crop (h : r+2 ≤ R) (y : Data R) : Data r :=
  ⟨fun i => y.regs ((Layout.low h).reg i), y.mem⟩

variable {args : List (Arg R)} {off : ℕ} {out : Fin R} {A : Segment r}
    {x : Data r} {m : ℕ}

theorem crop_bounded (h : r+2 ≤ R) (hy : y.Bounded W) (ok : Arg.Safe W y args) :
    (crop h (Arg.eval y args)).Bounded W := by
  have hy' := (Arg.run (At.whole (Arg.code args)) ok).bounded hy
  exact ⟨fun _ => hy'.1 _,hy'.2⟩

def exec (h : r+2 ≤ R) (args : List (Arg R)) (A : Segment r)
    (i : Fin r) (out : Fin R) :=
  Link.call (Layout.low h) args (A.close i) 0 out

theorem exec_good (h : r+2 ≤ R) (args : List (Arg R)) (ha : A.Good)
    (i : Fin r) (out : Fin R) : (exec h args A i out).Good :=
  Link.call_good _ _ (Segment.close_fixed ha i) _ _

theorem enter (h : r+2 ≤ R) (hl : r+2 ≤ off) (ha : ∀ a ∈ args, a.dest.val < off)
    (hp : A.Good) (ok : Arg.Safe W y args) (hy : y.Bounded W)
    (hb : (Arg.eval y args).regs (Layout.low h).base = 0)
    (hw : w ≤ W) (go : A.RunsTo w (crop h (Arg.eval y args)) x n)
    (i : Fin r) (out : Fin R) :
    ∃ z, (exec h args A i out).RunsTo W y z (Link.ticks args (n+1)) ∧
      z.regs out = x.regs i ∧ z.mem = x.mem ∧
      ∀ j : Fin R, off ≤ j.val → j ≠ out → z.regs j = y.regs j := by
  have at₀ : At (A.close i) 0 (A.code 0 ++ [.halt i]) := At.whole _
  have last := at₀.right.single
  rw [A.length] at last
  have fixed := (Segment.close_fixed hp i).2
  exact Link.native h hl ha fixed ok (crop_bounded h hy ok) (fun _ => rfl) hb
    (Arg.mem y args).symm (Runs.mono_width fixed (go at₀.left) hw)
    (step_halt (s := ⟨0+A.size,x⟩) last) out

end DFVS.Flat.LinkPorts
