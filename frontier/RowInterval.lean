import RowMask

/-! # Scanning all layers of one interval without seeking its end -/
namespace DFVS.Flat.RowControl
open Cslib.WordRAM Finset
open private next_spec from DFVS.Hierarchy

variable {h b a i n j : ℕ} {p : Profile h b} {g : Input h b} {x : Bank}

structure Level (p : Profile h b) (i : ℕ) (x : Bank) : Prop where
  upper : i+1 ≤ levels p.H
  index : x.i = i+1
  tower : x.t = DFVS.tower (i+1)
  u : x.u = period i
  ru : x.ru = p.r % x.u
  v : x.v = period (i+1)
  rv : x.rv = p.r % x.v

def state (x : Bank) (a j d s t : ℕ) : Bank :=
  {x with a := a-1,j := j,d := d,s := s,tmp := t}

theorem Level.state (hl : Level p i x) (a j d s t : ℕ) :
    Level p i (RowControl.state x a j d s t) :=
  ⟨hl.upper,hl.index,hl.tower,hl.u,hl.ru,hl.v,hl.rv⟩

def D (p : Profile h b) (a n : ℕ) := ∑ j ∈ Icc a n, p.z j
def S (p : Profile h b) (i a n : ℕ) :=
  ∑ j ∈ Icc a n, if j%period i = p.r%period i then p.w j else 0

def stage (p : Profile h b) (x : Bank) (i a n t : ℕ) :=
  state x a n (D p a n) (S p i a n) t

theorem layer (hl : Level g.p i x) (ha : a ∈ starts g.p.H g.p.r (i+1))
    (lo : a-1 ≤ n) (hi : n+1 ≤ stop g.p.H g.p.r (i+1) a) (t : ℕ) :
    ∃ u, Path g 42 (stage g.p x i a n t) 53 (stage g.p x i a (n+1) u) [] 10 := by
  have hn := hi.trans (stop_bounds ha).2
  have dd : D g.p a (n+1) = D g.p a n + g.p.z (n+1) := by
    unfold D
    rw [sum_Icc_succ_top (by omega)]
  have ss : S g.p i a (n+1) = S g.p i a n +
      (if (n+1)%x.u = x.ru then g.p.w (n+1) else 0) := by
    unfold S
    rw [sum_Icc_succ_top (by omega),hl.ru,hl.u]
  have fd : Fits g.w (D g.p a (n+1)) := by
    apply RadixStep.small g.hw
    have hle : D g.p a (n+1) ≤ g.p.budgetAt i a :=
      sum_le_sum_of_subset (Icc_subset_Icc_right hi)
    exact (hle.trans (RamTicket.budget_bound g.p i ⟨a,ha⟩)).trans (by omega)
  have fs : Fits g.w (S g.p i a (n+1)) := by
    apply RadixStep.small g.hw
    have hle : S g.p i a (n+1) ≤ g.p.sizeAt i a :=
      sum_le_sum_of_subset (Icc_subset_Icc_right hi)
    exact (hle.trans (RamTicket.size_bound g.p i ⟨a,ha⟩)).trans (by omega)
  have fe := g.layer hn
  have fz := g.fz.of_le (show g.z+n ≤ g.z+g.p.H by omega)
  let y := stage g.p x i a n t
  rw [dd] at fd
  by_cases e : (n+1)%x.u = x.ru
  · rw [if_pos e] at ss
    rw [ss] at fs
    refine ⟨g.p.w (n+1), .silent ?_⟩
    intro M out rows
    have hz : M (g.z+n) = g.p.z (n+1) := rows.size (n+1) (by omega) hn
    have hw := rows.width (n+1) (by omega) hn
    change Quiet _ _ _ _ 42 y 53 (state x a (n+1) _ _ _) _
    rw [dd,ss,← hw,← hz]
    exact intervalAdd g.cache M out y fz (by change Fits _ (D _ _ _ + M (g.z+n)); rw [hz]; exact fd)
      fe (fe.of_le (Nat.mod_le _ _)) e (fe.of_le (Nat.sub_le _ _))
      (g.fb.of_le (by change g.base+(n+1-1) ≤ _; omega))
      (by change Fits _ (S _ _ _ _ + M (g.base+(n+1-1))); rw [hw]; exact fs)
  rw [if_neg e,add_zero] at ss
  refine ⟨(n+1)%x.u,.go (t := 7) ?_ (by decide)⟩
  intro M out rows
  have hz : M (g.z+n) = g.p.z (n+1) := rows.size (n+1) (by omega) hn
  change Quiet _ _ _ _ 42 y 53 (state x a (n+1) _ _ _) _
  rw [dd,ss,← hz]
  exact intervalSkip g.cache M out y fz
    (by change Fits _ (D _ _ _ + M (g.z+n)); rw [hz]; exact fd) fe (fe.of_le (Nat.mod_le _ _)) e

def endPC (p : Profile h b) (i a n : ℕ) :=
  if n = stop p.H p.r (i+1) a then 59 else 42

theorem boundary (hl : Level g.p i x) (ha : a ∈ starts g.p.H g.p.r (i+1))
    (lo : a ≤ n) (hi : n ≤ stop g.p.H g.p.r (i+1) a) (t : ℕ) :
    ∃ u, Path g 53 (stage g.p x i a n t) (endPC g.p i a n) (stage g.p x i a n u) [] 6 := by
  let y := stage g.p x i a n t
  have hn := hi.trans (stop_bounds ha).2
  by_cases last : n = g.p.H
  · rw [endPC,if_pos (by have := stop_bounds ha; omega)]
    exact ⟨t,.go (fun _ _ _ => intervalLast _ _ _ y last) (by decide)⟩
  have fe := g.layer (show n+1 ≤ g.p.H by omega)
  have link : n = stop g.p.H g.p.r (i+1) a ↔
      x.i < levels g.p.H ∧ (n+1)%x.v = x.rv := by
    rw [hl.rv,hl.v,hl.index]
    constructor
    · intro he
      have hh := (next_spec ha).2.resolve_left (by omega)
      rw [← he] at hh
      exact (mem_starts.mp hh).2.2.resolve_left (by have := (mem_starts.mp ha).1; omega)
    rintro ⟨h₁,h₂⟩
    have hm : n+1 ∈ starts g.p.H g.p.r (i+1) :=
      mem_starts.mpr ⟨by omega,by omega,.inr ⟨h₁,h₂⟩⟩
    have := stop_lt ha hm (by omega)
    omega
  by_cases e : x.i = levels g.p.H
  · rw [endPC,if_neg (fun h => (link.mp h).1.ne e)]
    exact ⟨t,.go (fun _ _ _ => intervalMore _ _ _ y last e) (by decide)⟩
  have he : x.i < levels g.p.H := lt_of_le_of_ne (hl.index.le.trans hl.upper) e
  by_cases hit : (n+1)%x.v = x.rv
  · rw [endPC,if_pos (link.mpr ⟨he,hit⟩)]
    exact ⟨(n+1)%x.v,.go (fun _ _ _ =>
      intervalHit _ _ _ y last e fe (fe.of_le (Nat.mod_le _ _)) hit) (by decide)⟩
  rw [endPC,if_neg (fun h => hit (link.mp h).2)]
  exact ⟨(n+1)%x.v,.silent (fun _ _ _ =>
    intervalMiss _ _ _ y last e fe (fe.of_le (Nat.mod_le _ _)) hit)⟩

theorem intervalPrefix (hl : Level g.p i x) (ha : a ∈ starts g.p.H g.p.r (i+1))
    (lo : a-1 ≤ n) (hi : n ≤ stop g.p.H g.p.r (i+1) a) :
    ∃ t, Path g 42 (state x a (a-1) 0 0 x.tmp) (endPC g.p i a n)
      (stage g.p x i a n t) [] (16*(n+1-a)) := by
  have h1 := (mem_starts.mp ha).1
  induction n,lo using Nat.le_induction with
  | base =>
    refine ⟨x.tmp,?_⟩
    have hlt : a-1 < a := by omega
    rw [endPC,if_neg (by have := (stop_bounds ha).1; omega)]
    simp only [stage,D,S,Icc_eq_empty_of_lt hlt,sum_empty,
      show a-1+1-a = 0 by omega,mul_zero]
    exact .refl ..
  | succ n lo ih =>
    obtain ⟨t,pre⟩ := ih (by omega)
    rw [endPC,if_neg (by omega)] at pre
    obtain ⟨u,go⟩ := layer hl ha lo hi t
    obtain ⟨v,br⟩ := boundary hl ha (by omega) hi u
    exact ⟨v,(pre.seq go).thenGo br (by omega)⟩

theorem interval (hl : Level g.p i x) (ha : a ∈ starts g.p.H g.p.r (i+1))
    (hx : x.j = a-1) :
    let b := stop g.p.H g.p.r (i+1) a
    ∃ u, Path g 38 x 59 (state x a b (g.p.budgetAt i a) (g.p.sizeAt i a) u)
      [] (4+16*(b+1-a)) := by
  have b := stop_bounds ha
  have h1 := (mem_starts.mp ha).1
  obtain ⟨u,go⟩ := intervalPrefix (g := g) hl ha (by omega) le_rfl
  rw [endPC,if_pos rfl] at go
  have start : Path g 38 x 42 (state x a (a-1) 0 0 x.tmp) [] 4 := by
    apply Path.silent
    intro M out _
    unfold state
    rw [← hx]
    exact intervalStart _ _ _ x (by change x.j ≠ g.p.H; omega)
  exact ⟨u,start.seq go⟩

end DFVS.Flat.RowControl
