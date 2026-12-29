import RowInterval

/-! # Streaming the interval options and their ordered slot requests -/
namespace DFVS.Flat.RowControl
open Cslib.WordRAM Finset
open RadixStep (Request)
open private next_spec from DFVS.Hierarchy

variable {h b a i n j : ℕ} {g : Input h b} {x : Bank}

theorem slots (hx : x.s = n) (hi : x.i = i) (hf : Fits g.w n) :
    Path g 63 x 38 {x with s := 0} (List.replicate n (.slot i)) (4*n+1) := by
  induction n generalizing x with
  | zero =>
    have e : {x with s := 0} = x := by cases x; simp_all only
    rw [e]
    exact .silent fun _ _ _ => slotDone _ _ _ _ hx
  | succ n ih =>
    have a : Path g 63 x 64 x [] 1 :=
      .silent fun _ _ _ => slotMore _ _ _ _ (by omega)
    have b : Path g 64 x 65 x [.slot i] 1 :=
      .emit (by rw [← hi]; rfl)
    have c : Path g 65 x 63 {x with s := n} [] 2 := by
      have he : x.s-1 = n := by omega
      rw [← he]
      exact .silent fun _ _ _ => slotNext _ _ _ _ (hf.of_le (by omega))
    rw [List.replicate_succ]
    exact ((a.seq b).thenGo c (n := 4) le_rfl).join (ih rfl hi (hf.of_le (by omega))) (by omega)

theorem splitBlock (hl : Level g.p i x) (ha : a ∈ starts g.p.H g.p.r (i+1))
    (hx : x.j = a-1) :
    let k := stop g.p.H g.p.r (i+1) a
    ∃ y, Level g.p i y ∧ y.j = k ∧
      Path g 38 x 38 y (block g.p i a) (20*(k+1-a)+4*(block g.p i a).length) := by
  let k := stop g.p.H g.p.r (i+1) a
  obtain ⟨u,go⟩ := interval hl ha hx
  let z := state x a k (g.p.budgetAt i a) (g.p.sizeAt i a) u
  have opt : Path g 59 z 63 z [option g.p i a] 3 := by
    rw [option]
    split
    next h =>
      have t : Path g 59 z 62 z [] 1 :=
        .silent fun _ _ _ => firstTest _ _ _ _ (by change a-1 = 0; omega)
      exact t.join (.emit rfl) (by decide)
    next h =>
      have t : Path g 59 z 60 z [] 1 :=
        .silent fun _ _ _ => optionTest _ _ _ _ (by
          change a-1 ≠ 0
          have := (mem_starts.mp ha).1
          omega)
      have s : Path g 60 z 61 z [.options (g.p.budgetAt i a) (g.p.sizeAt i a)] 1 :=
        .emit rfl
      exact (t.seq s).thenGo (.silent fun _ _ _ => optionNext _ _ _ _) le_rfl
  have fs := RadixStep.small g.hw ((RamTicket.size_bound g.p i ⟨a,ha⟩).trans (by omega))
  have emit := slots (g := g) (x := z) rfl hl.index fs
  refine ⟨{z with s := 0},hl.state _ _ _ 0 _,rfl,(go.seq opt).join emit ?_⟩
  rw [block,List.length_cons,List.length_replicate]
  have := (stop_bounds ha).1
  have : z.s = g.p.sizeAt i a := rfl
  omega

theorem intervals (hl : Level g.p i x) (L : List ℕ) (ho : L.Pairwise (· < ·))
    (hm : ∀ a, a ∈ L ↔ a ∈ starts g.p.H g.p.r (i+1) ∧ x.j < a)
    (he : x.j = g.p.H ∨ x.j+1 ∈ starts g.p.H g.p.r (i+1)) :
    let R := L.flatMap (block g.p i)
    ∃ y, y.i = i+1 ∧ y.t = tower (i+1) ∧
      Path g 38 x 30 y R (20*(g.p.H-x.j)+4*R.length+1) := by
  induction L generalizing x with
  | nil =>
    have hx : x.j = g.p.H :=
      he.resolve_right fun h => List.not_mem_nil ((hm _).mpr ⟨h,by omega⟩)
    exact ⟨x,hl.index,hl.tower,.go (fun _ _ _ => levelDone _ _ _ _ hx) (by omega)⟩
  | cons a L ih =>
    obtain ⟨lt,ho⟩ := List.pairwise_cons.mp ho
    obtain ⟨ha,ax⟩ := (hm a).mp List.mem_cons_self
    have ⟨ak,kh⟩ := stop_bounds ha
    have next := he.resolve_left (by omega)
    have first : x.j = a-1 := by
      rcases List.mem_cons.mp ((hm _).mpr ⟨next,by omega⟩) with h|h
      · omega
      have := lt _ h
      omega
    obtain ⟨z,hz,hk,go⟩ := splitBlock hl ha first
    have mt : ∀ j, j ∈ L ↔ j ∈ starts g.p.H g.p.r (i+1) ∧ z.j < j := by
      intro j
      constructor
      · intro hj
        have hs := ((hm _).mp (List.mem_cons_of_mem _ hj)).1
        exact ⟨hs,hk.trans_lt (stop_lt ha hs (lt _ hj))⟩
      rintro ⟨hj,hh⟩
      exact (List.mem_cons.mp ((hm _).mpr ⟨hj,by omega⟩)).resolve_left (by omega)
    obtain ⟨y,hi,ht,tail⟩ := ih hz ho mt (by rw [hk]; exact (next_spec ha).2)
    simp only [List.flatMap_cons,List.length_append]
    exact ⟨y,hi,ht,go.join tail (by omega)⟩

theorem planLevel (g : Input h b) (hi : i < levels g.p.H)
    (hx : x.i = i) (ht : x.t = tower i) :
    ∃ y, y.i = i+1 ∧ y.t = tower (i+1) ∧ Path g 30 x 30 y (row g.p i)
      (9+20*g.p.H+4*(row g.p i).length) := by
  let y := {x with i := i+1, t := tower (i+1), u := period i, ru := g.p.r%period i,
                   v := period (i+1), rv := g.p.r%period (i+1), j := 0}
  have start : Path g 30 x 38 y [] 8 := by
    have hu : x.t*x.t = period i := by rw [ht,square]
    have ft : 1 <<< x.t = tower (i+1) := by rw [ht,shift]
    have hv : (1 <<< x.t)*(1 <<< x.t) = period (i+1) := by rw [ft,square]
    have fu := g.period hi.le
    have fv := g.period hi
    have fr := fu.of_le (Nat.mod_lt g.p.r (period_pos i)).le
    have fs := fv.of_le (Nat.mod_lt g.p.r (period_pos (i+1))).le
    have fh := g.tower hi
    have fi := g.level.of_le hi
    rw [← hu] at fu fr
    rw [← hv] at fv fs
    rw [← ft] at fh
    rw [← hx] at fi
    apply Path.silent
    intro M out _
    unfold y
    rw [← hu,← hv,← ft,← hx]
    exact planStart _ _ _ _ (by change x.i ≠ levels g.p.H; omega) fu fr fi fh fv fs
  have hl : Level g.p i y := ⟨hi,rfl,rfl,rfl,rfl,rfl,rfl⟩
  let L := starts g.p.H g.p.r (i+1)
  have hm : ∀ a, a ∈ L.sort (· ≤ ·) ↔ a ∈ L ∧ y.j < a := by
    intro a
    rw [mem_sort]
    exact ⟨fun m => ⟨m,(mem_starts.mp m).1⟩,And.left⟩
  have hh : g.p.H > 0 := by
    by_contra! h
    have := levels_le (H := g.p.H) (i := 0) (by omega)
    omega
  obtain ⟨z,hz,t,go⟩ := intervals hl (L.sort (· ≤ ·))
    (List.sortedLT_iff_pairwise.mp (sortedLT_sort _)) hm (.inr (one_mem_starts hh _ _))
  exact ⟨z,hz,t,start.join go (by change 8+(20*(g.p.H-0)+4*(row g.p i).length+1) ≤ _; omega)⟩

theorem planPrefix (g : Input h b) (hx : x.i = 0) (ht : x.t = 1)
    (hn : n ≤ levels g.p.H) :
    ∃ y, y.i = n ∧ y.t = tower n ∧ Path g 30 x 30 y (plan g.p n)
      (n*(9+20*g.p.H)+4*(plan g.p n).length) := by
  induction n with
  | zero =>
    exact ⟨x,hx,ht,(Path.refl ..).weaken (Nat.zero_le _)⟩
  | succ n ih =>
    obtain ⟨y,hy,ty,go⟩ := ih (by omega)
    obtain ⟨z,hz,tz,last⟩ := planLevel g hn hy ty
    rw [plan,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.succ_mul]
    exact ⟨z,hz,tz,go.join last (by unfold plan; omega)⟩

def cost (p : Profile h b) := frontCost p.H + levels p.H*(9+20*p.H) +
  4*(plan p (levels p.H)).length + 2

theorem route (g : Input h b) :
    ∃ y t, t+1 ≤ cost g.p ∧ Path g 0 (entry h) 67 y (requests g.p) t := by
  obtain ⟨x,hx,ht,pre⟩ := front g
  obtain ⟨y,hy,_,go⟩ := planPrefix g hx ht le_rfl
  have stop : Path g 30 y 67 y [] 1 := .silent fun _ _ _ => planDone _ _ _ _ hy
  rw [requests,← List.append_assoc]
  exact ⟨y,cost g.p-1,by unfold cost; omega,(pre.seq go).thenGo stop (by unfold cost; omega)⟩

end DFVS.Flat.RowControl
