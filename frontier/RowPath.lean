import RowInstr

/-! # Symbolic paths of the row control on arbitrary live memories -/
namespace DFVS.Flat.RowControl
open Cslib.WordRAM
open Induce (Mem)
open RadixStep (Request)
open RamTicket (wordBits level_bound tower_fits)

structure Input (h b : ℕ) where
  p : Profile h b
  w : ℕ
  base : ℕ
  z : ℕ
  hw : wordBits h b ≤ w
  fb : Fits w (base+p.H)
  fz : Fits w (z+p.H)

variable {h b i n k t u v q l e : ℕ} {x y z : Bank} {r : Request} {L R : List Request}

def Input.cache (g : Input h b) : Cache :=
  ⟨g.base,g.z,g.p.H,levels g.p.H,g.p.r⟩

def Input.rows (g : Input h b) (M : Mem) := ProfileParse.Rows M g.base g.z g.p

theorem Input.level (g : Input h b) : Fits g.w (levels g.p.H) :=
  RadixStep.small g.hw ((level_bound g.p).trans (by omega))

theorem Input.period (g : Input h b) (hi : i ≤ levels g.p.H) : Fits g.w (DFVS.period i) :=
  Fits.mono (tower_fits g.p hi).2 g.hw

theorem Input.tower (g : Input h b) (hi : i ≤ levels g.p.H) : Fits g.w (DFVS.tower i) :=
  Fits.mono (tower_fits g.p hi).1 g.hw

theorem Input.layer (g : Input h b) (hi : i ≤ g.p.H) : Fits g.w i :=
  g.fb.of_le (hi.trans (Nat.le_add_left _ _))

inductive Path (g : Input h b) : ℕ → Bank → ℕ → Bank → List Request → ℕ → Prop where
  | go {p q t n : ℕ} {x y : Bank}
      (tr : ∀ M out, g.rows M → Quiet g.w g.cache M out p x q y t) (le : t ≤ n) :
      Path g p x q y [] n
  | emit {p : ℕ} {x : Bank} {r : Request}
      (sig : signal x p = some r) : Path g p x (p+1) x [r] 1
  | join {p q l t u n : ℕ} {x y z : Bank} {A B : List Request}
      (a : Path g p x q y A t) (b : Path g q y l z B u) (le : t+u ≤ n) :
      Path g p x l z (A++B) n

variable {g : Input h b}

theorem Path.seq (a : Path g e x q y L t) (b : Path g q y l z R u) :
    Path g e x l z (L++R) (t+u) := .join a b le_rfl

theorem Path.thenGo (a : Path g e x q y L t) (b : Path g q y l z [] u) (le : t+u ≤ n) :
    Path g e x l z L n := by simpa only [List.append_nil] using a.join b le

theorem Path.silent (tr : ∀ M out, g.rows M → Quiet g.w g.cache M out e x q y t) :
    Path g e x q y [] t := .go tr le_rfl

theorem Path.refl (g : Input h b) (e : ℕ) (x : Bank) : Path g e x e x [] 0 :=
  .silent fun _ _ _ => .done

theorem Path.weaken (a : Path g e x q y L t) (le : t ≤ n) :
    Path g e x q y L n := a.thenGo (.refl ..) le

def masks (p : Profile h b) (n : ℕ) : List Request :=
  (List.range n).map fun i => .pick (p.count i) (p.count (i+1))

def cuts (p : Profile h b) (n : ℕ) : List Request :=
  (List.range n).map fun j => .cut (p.z (j+1))

def option (p : Profile h b) (i a : ℕ) : Request :=
  if a = 1 then .pick 0 0 else .options (p.budgetAt i a) (p.sizeAt i a)

def block (p : Profile h b) (i a : ℕ) : List Request :=
  option p i a :: List.replicate (p.sizeAt i a) (.slot (i+1))

def row (p : Profile h b) (i : ℕ) : List Request :=
  ((starts p.H p.r (i+1)).sort (· ≤ ·)).flatMap (block p i)

def plan (p : Profile h b) (n : ℕ) : List Request :=
  (List.range n).flatMap (row p)

def requests (p : Profile h b) :=
  masks p (levels p.H - 1) ++ (cuts p p.H ++ plan p (levels p.H))

theorem shift (i : ℕ) : 1 <<< tower i = tower (i+1) := by
  rw [RadixStep.power_value,tower_succ]

theorem square (i : ℕ) : tower i * tower i = period i := (sq _).symm

end DFVS.Flat.RowControl
