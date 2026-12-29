import MaskDiff

/-! # Feeding the six network masks from resident banks -/
namespace DFVS.Flat.CutLoad
open Cslib.WordRAM
open Induce (Mem)
open Slots (BankAt Words GraphAt Keep width)
open Indexed (Mask diff zero)
open Pivot (base)
open MaskLoad (Setup Minus move stay clear minus same)

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {M N P : Mem}
    {q : ℕ} {W L C S T U I D : Mask V}

theorem big (hq : 0 < q) : 42*q ≤ base q := by
  have := Nat.le_mul_of_pos_left q hq
  unfold base
  omega

inductive Mode where | cut | gate | child

variable {r : Mode}

def cost (d : Indexed.Data V) : Mode → ℕ
  | .cut => 3*(9*d.vs.length+2) + 3*(15*d.vs.length+2)
  | .gate => 2*(9*d.vs.length+2) + 4*(15*d.vs.length+2)
  | .child => 2*(9*d.vs.length+2)

def excess (d : Indexed.Data V) : Mode → ℕ
  | .cut => 36*d.vs.length
  | .gate => 42*d.vs.length
  | .child => 0

theorem cost_le (d : Indexed.Data V) (r : Mode) : cost d r ≤ NetMasks.cost d + excess d r := by
  cases r <;> simp only [cost,excess,NetMasks.cost,Publish.cost] <;> omega

inductive Input (q : ℕ) (M : Mem) (key : V → ℕ) :
    Mask V → Mask V → Mask V → Mask V → Mask V → Mask V → Mode → Prop where
  | cut {W S U : Mask V} (w : BankAt M key W (14*q)) (s : BankAt M key S (22*q))
      (u : BankAt M key U (21*q)) : Input q M key W S zero U zero zero .cut
  | gate {W L C T : Mask V} (w : BankAt M key W (14*q)) (l : BankAt M key L (22*q))
      (c : BankAt M key C (20*q)) (t : BankAt M key T (23*q)) :
      Input q M key W (diff L C) T zero zero zero .gate
  | child {W S T U I D : Mask V} (w : BankAt M key W (14*q)) (s : BankAt M key S q)
      (t : BankAt M key T (2*q)) (u : BankAt M key U (3*q))
      (i : BankAt M key I 0) (dropped : BankAt M key D (5*q)) :
      Input q M key W S T U I D .child

abbrev Copy (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (X : Mask V) (a c : ℕ) :=
  Scatter.Copied (width q) M N key d X q (8*q) a c

inductive Moves (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V) :
    Mask V → Mask V → Mask V → Mask V → Mask V → Mask V → Mode → Prop where
  | cut {W S U : Mask V} {A B F G H : Mem} (w : Copy q M A key d W (14*q) 0)
      (s : Copy q A B key d S (22*q) q) (t : Minus q B F d (14*q) (14*q) (2*q))
      (u : Copy q F G key d U (21*q) (3*q))
      (i : Minus q G H d (14*q) (14*q) (4*q)) (dropped : Minus q H N d (14*q) (14*q) (5*q)) :
      Moves q M N key d W S zero U zero zero .cut
  | gate {W T : Mask V} {A B F G H : Mem} {S : Mask V} (w : Copy q M A key d W (14*q) 0)
      (s : Minus q A B d (22*q) (20*q) q) (t : Copy q B F key d T (23*q) (2*q))
      (u : Minus q F G d (14*q) (14*q) (3*q))
      (i : Minus q G H d (14*q) (14*q) (4*q)) (dropped : Minus q H N d (14*q) (14*q) (5*q)) :
      Moves q M N key d W S T zero zero zero .gate
  | child {W S T U I D : Mask V} {A : Mem} (i : Copy q M A key d I 0 (4*q)) (w : Copy q A N key d W (14*q) 0) :
      Moves q M N key d W S T U I D .child

private theorem swap (h : Setup q M key d) (pw : Publish.Written q M P key d W 0)
    (pi : Publish.Written q P N key d I (4*q)) (hw : BankAt M key W (14*q))
    (hi : BankAt M key I 0) :
    ∃ A, Copy q M A key d I 0 (4*q) ∧ Copy q A N key d W (14*q) 0 := by
  have := big h.hq
  have before := move h pw (by omega) hw (.inr (by omega)) (by omega)
  have a := Publish.execute (g := 4*q) h.hm h.hd h.hn h.hv h.hg.diagonal (by omega) I
  have i := move h a (by omega) hi (.inl (by omega)) (by omega)
  have k := h.step a (by omega)
  have b := Publish.execute (g := 0) k.hm k.hd k.hn k.hv k.hg.diagonal (by omega) W
  have w := move k b (by omega) (hw.frame h.hn.lt (a.frame.keep (.inr (by omega))))
    (.inr (by omega)) (by omega)
  have eq := same (h.step pw (by omega)) pi (by omega) (a.result.frame h.hn.lt
    (b.frame.keep (.inr (by omega)))) (by
      intro z neq
      by_cases hz : ∃ v, z = key v+0
      · obtain ⟨v,rfl⟩ := hz
        rw [w.written,before.written]
      have ne := fun v e => hz ⟨v,e⟩
      rw [w.untouched z ne,before.untouched z ne,i.untouched z neq])
  rw [eq]; exact ⟨_,i,w⟩

theorem moves (h : Setup q M key d) (t : NetMasks.Built q M N key d W S T U I D)
    (h₀ : Input q M key W S T U I D r) : Moves q M N key d W S T U I D r := by
  obtain ⟨A,B,F,G,H,a,b,f,g,r,z⟩ := t.trace
  have ha := h.step a (by omega)
  have hb := ha.step b (by omega)
  have hf := hb.step f (by omega)
  have hg := hf.step g (by omega)
  have hh := hg.step r (by omega)
  have ka : Keep M A (14*q) (base q) := a.frame.keep (.inr (by omega))
  have kb := ka.trans (b.frame.keep (.inr (by omega)))
  have kf := kb.trans (f.frame.keep (.inr (by omega)))
  have kg := kf.trans (g.frame.keep (.inr (by omega)))
  have kh := kg.trans (r.frame.keep (.inr (by omega)))
  have := big h.hq
  cases h₀ with
  | cut w s u =>
    exact .cut (move h a (by omega) w (.inr (by omega)) (by omega))
      (move ha b (by omega) (s.frame h.hn.lt (ka.sub (by omega) (by omega))) (.inr (by omega)) (by omega))
      (clear hb f (by omega) (w.frame h.hn.lt (kb.sub le_rfl (by omega))) (by omega) (by omega))
      (move hf g (by omega) (u.frame h.hn.lt (kf.sub (by omega) (by omega))) (.inr (by omega)) (by omega))
      (clear hg r (by omega) (w.frame h.hn.lt (kg.sub le_rfl (by omega))) (by omega) (by omega))
      (clear hh z (by omega) (w.frame h.hn.lt (kh.sub le_rfl (by omega))) (by omega) (by omega))
  | gate w l c term =>
    exact .gate (move h a (by omega) w (.inr (by omega)) (by omega))
      (minus ha b (by omega) (l.frame h.hn.lt (ka.sub (by omega) (by omega)))
        (c.frame h.hn.lt (ka.sub (by omega) (by omega))) (by omega) (by omega) (by omega) (by omega))
      (move hb f (by omega) (term.frame h.hn.lt (kb.sub (by omega) (by omega))) (.inr (by omega)) (by omega))
      (clear hf g (by omega) (w.frame h.hn.lt (kf.sub le_rfl (by omega))) (by omega) (by omega))
      (clear hg r (by omega) (w.frame h.hn.lt (kg.sub le_rfl (by omega))) (by omega) (by omega))
      (clear hh z (by omega) (w.frame h.hn.lt (kh.sub le_rfl (by omega))) (by omega) (by omega))
  | child w s t u i dropped =>
    have keep : Keep M A q (6*q) := a.frame.keep (.inr (by omega))
    obtain rfl := stay ha b (by omega) (s.frame h.hn.lt (keep.sub le_rfl (by omega)))
    obtain rfl := stay hb f (by omega) (t.frame h.hn.lt (keep.sub (by omega) (by omega)))
    obtain rfl := stay hf g (by omega) (u.frame h.hn.lt (keep.sub (by omega) (by omega)))
    have kd := (keep.sub (show q ≤ 5*q by omega) (show 5*q+q ≤ 6*q by omega)).trans
      (r.frame.keep (.inr (by omega)))
    obtain rfl := stay hh z (by omega) (dropped.frame h.hn.lt kd)
    obtain ⟨_,x,y⟩ := swap h a r w i
    exact .child x y

end DFVS.Flat.CutLoad
