import RowPath

/-! # Consecutive anchor counts and the deletion-array sweep -/
namespace DFVS.Flat.RowControl
open Cslib.WordRAM
open RadixStep (Request)

variable {h b i n : ℕ} (g : Input h b) (x : Bank)

theorem countPrefix (hu : x.u = period i) (ht : x.ru = g.p.r%x.u)
    (hj : x.j = 0) (hs : x.s = 0) (hn : n ≤ g.p.H) :
    ∃ a, Path g 8 x 8 {x with j := n, s := anchor n g.p.r g.p.w i, tmp := a} [] (9*n) := by
  induction n with
  | zero =>
    have e : {x with j := 0, s := anchor 0 g.p.r g.p.w i, tmp := x.tmp} = x := by
      rw [show anchor 0 g.p.r g.p.w i = 0 by simp [anchor]]
      cases x; simp_all only
    exact ⟨x.tmp,by rw [e]; exact .refl ..⟩
  | succ n ih =>
    obtain ⟨a,go⟩ := ih (by omega)
    let y := {x with j := n, s := anchor n g.p.r g.p.w i, tmp := a}
    have ht' : anchor (n+1) g.p.r g.p.w i = anchor n g.p.r g.p.w i +
        if (n+1)%x.u = x.ru then g.p.w (n+1) else 0 := by
      rw [ht,hu,anchor,upto_succ]
      rfl
    rw [ht']
    have fe := g.layer hn
    have hn' : n ≠ g.p.H := by omega
    by_cases hit : (n+1)%x.u = x.ru
    · rw [if_pos hit]
      refine ⟨g.p.w (n+1),go.thenGo (.go (t := 9) ?_ le_rfl) (by omega)⟩
      intro M out rows
      have he := rows.width (n+1) (by omega) hn
      have hf : Fits g.w (anchor n g.p.r g.p.w i + M (g.base+(n+1-1))) := by
        rw [he]
        rw [if_pos hit] at ht'
        exact RadixStep.small g.hw ((ht'.ge.trans (ProfileScore.prefix_le g.p g.p.r i hn)).trans
          (by omega))
      rw [← he]
      exact maskAdd g.cache M out y hn' fe (fe.of_le (Nat.mod_le _ _)) hit
        (fe.of_le (Nat.sub_le _ _)) (g.fb.of_le (by change g.base+(n+1-1) ≤ _; omega)) hf
    rw [if_neg hit,add_zero]
    exact ⟨(n+1)%x.u,go.thenGo (.silent fun M out _ =>
      maskSkip g.cache M out y hn' fe (fe.of_le (Nat.mod_le _ _)) hit) (by omega)⟩

theorem mask (hi : i < levels g.p.H - 1) (hx : x.i = i)
    (ht : x.t = tower i) (hd : x.d = g.p.count i) :
    ∃ y, y.i = i+1 ∧ y.t = tower (i+1) ∧ y.d = g.p.count (i+1) ∧
      Path g 0 x 0 y [.pick (g.p.count i) (g.p.count (i+1))] (12+9*g.p.H) := by
  have he : 1 <<< x.t = tower (i+1) := by rw [ht,shift]
  have hu : (1 <<< x.t) * (1 <<< x.t) = period (i+1) := by rw [he,square]
  have hf : Fits g.w ((1 <<< x.t) * (1 <<< x.t)) := by rw [hu]; exact g.period (by omega)
  let y := {x with i := x.i+1, t := 1 <<< x.t, u := period (i+1),
                   ru := g.p.r%period (i+1), j := 0, s := 0, tmp := levels g.p.H-1}
  have begin : Path g 0 x 8 y [] 8 := by
    apply Path.silent
    intro M out _
    unfold y
    rw [← hu]
    exact maskStart _ _ _ _ (g.level.of_le (Nat.sub_le _ _))
      (by change x.i ≠ levels g.p.H-1; omega)
      (g.level.of_le (by omega))
      (by rw [he]; exact g.tower (by omega)) hf
      (hf.of_le (Nat.mod_lt _ (by rw [hu]; exact period_pos _)).le)
  obtain ⟨a,go⟩ := countPrefix g y (i := i+1) rfl rfl rfl rfl le_rfl
  let z := {y with j := g.p.H,s := g.p.count (i+1),tmp := a}
  have stop : Path g 8 z 18 z [] 1 := .silent fun _ _ _ => maskEnd _ _ _ _ rfl
  have emit : Path g 18 z 19 z [.pick (g.p.count i) (g.p.count (i+1))] 1 :=
    .emit (by change some (Request.pick x.d _) = _; rw [hd])
  have resume : Path g 19 z 0 {z with d := z.s} [] 2 :=
    .silent fun _ _ _ => maskNext _ _ _ _
  exact ⟨{z with d := z.s},congrArg Nat.succ hx,he,rfl,
    (((begin.seq go).seq stop).seq emit).thenGo resume (by omega)⟩

theorem maskPrefix (hn : n ≤ levels g.p.H - 1) :
    ∃ y, y.i = n ∧ y.t = tower n ∧ y.d = g.p.count n ∧
      Path g 0 (entry h) 0 y (masks g.p n) (n*(12+9*g.p.H)) := by
  induction n with
  | zero =>
    rw [zero_mul]
    exact ⟨entry h,rfl,rfl,((anchor_zero _ _ _).trans g.p.sw).symm,.refl ..⟩
  | succ n ih =>
    obtain ⟨x,hx,ht,hd,go⟩ := ih (by omega)
    obtain ⟨y,hy,hy',hc,t⟩ := mask g x hn hx ht hd
    rw [masks,List.range_succ,List.map_append,Nat.succ_mul]
    exact ⟨y,hy,hy',hc,go.seq t⟩

theorem cutPrefix (hx : x.j = 0) (hn : n ≤ g.p.H) :
    ∃ y, y.j = n ∧ Path g 22 x 22 y (cuts g.p n) (6*n) := by
  induction n with
  | zero => exact ⟨x,hx,.refl ..⟩
  | succ n ih =>
    obtain ⟨y,hy,go⟩ := ih (by omega)
    let z := {y with tmp := g.p.z (n+1)}
    have next : Path g 22 y 25 z [] 3 := by
      apply Path.silent
      intro M out rows
      have hz : M (g.z+y.j) = g.p.z (n+1) := by rw [hy]; exact rows.size _ (by omega) hn
      unfold z
      rw [← hz]
      exact cutRead _ _ _ _ (by change y.j ≠ g.p.H; omega)
        (g.fz.of_le (by change g.z+y.j ≤ _; omega))
    have emit : Path g 25 z 26 z [.cut (g.p.z (n+1))] 1 := .emit rfl
    have resume : Path g 26 z 22 {z with j := z.j+1} [] 2 :=
      .silent fun _ _ _ => cutNext _ _ _ _ (g.layer (by change y.j+1 ≤ _; omega))
    rw [cuts,List.range_succ,List.map_append]
    exact ⟨{z with j := z.j+1},congrArg Nat.succ hy,go.join ((next.seq emit).thenGo resume
      (n := 6) le_rfl) (by omega)⟩

def frontCost (H : ℕ) := (levels H-1)*(12+9*H) + 6*H + 6

theorem front :
    ∃ y, y.i = 0 ∧ y.t = 1 ∧ Path g 0 (entry h) 30 y
      (masks g.p (levels g.p.H-1) ++ cuts g.p g.p.H) (frontCost g.p.H) := by
  obtain ⟨x,hx,_,_,go⟩ := maskPrefix g le_rfl
  let y := {x with j := 0, tmp := levels g.p.H-1}
  have start : Path g 0 x 22 y [] 3 :=
    .silent fun _ _ _ => maskDone _ _ _ _ (g.level.of_le (Nat.sub_le _ _)) hx
  obtain ⟨z,hz,cuts⟩ := cutPrefix g y rfl le_rfl
  have done : Path g 22 z 30 {z with i := 0,t := 1} [] 3 :=
    .silent fun _ _ _ => cutDone _ _ _ _ hz
  exact ⟨{z with i := 0,t := 1},rfl,rfl,(go.seq (start.seq cuts)).thenGo done
    (by unfold frontCost; omega)⟩

end DFVS.Flat.RowControl
