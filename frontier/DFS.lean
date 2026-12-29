import Branch

/-!
# Depth-first traversal with a residual budget

The proof decomposes a run into subtrees even though there are no recursive
calls in the machine text. The entry of each subtree is the entry of its
first leaf. Its normal exit is distinguished by the cursor on the way back.
-/
namespace DFVS.Flat.Search
open Cslib.WordRAM Indexed.Relax

variable {n w k d r i : ℕ} {es : List (Fin n × Fin n)} {X : Finset (Fin n)}
  {z : Machine}

theorem traversal (hw : Bounds w n es.length)
    (leaf : ∀ {r X z}, Ready es k d r X z →
      To w z.pc z.data (Subtree es k d r 0 X) (treeTime n es.length 0 r))
    (hi : i ≤ n) (hx : Above i X) (hr : Fits w r) (hz : Ready es k d r X z) :
    To w z.pc z.data (Subtree es k d r i X) (treeTime n es.length i r) := by
  induction i generalizing r X z with
  | zero => exact leaf hz
  | succ i ih =>
    let v : Fin n := ⟨i,hi⟩
    have left := ih (Nat.le_of_succ_le hi) (above_down _ hx) hr hz
    cases r with
    | zero =>
      refine left.bind (b := 5) (treeTime_zero _ _ _) ?_
      intro z₁ h₁
      rcases h₁ with ⟨Y,hY,hy⟩ | ⟨hf,hb⟩
      · exact To.stop (.inl ⟨Y,(ext_no _ _ _).mpr hY,hy⟩)
      · refine (exhausted hw v hx hb).map fun s hs => .inr ⟨?_,hs⟩
        rintro ⟨Y,hY,hy⟩
        exact hf ⟨Y,(ext_no _ _ _).mp hY,hy⟩
    | succ r =>
      refine left.bind (b := 8 + (treeTime n es.length i r + 7)) (treeTime_succ _ _ _ _) ?_
      intro z₁ h₁
      rcases h₁ with ⟨Y,hY,hy⟩ | ⟨hf,hb⟩
      · exact To.stop (.inl ⟨Y,(ext_succ v r hx Y).mpr (.inl hY),hy⟩)
      refine (descend hw v hx hr hb).bind (b := treeTime n es.length i r+7) le_rfl ?_
      intro z₂ h₂
      have right := ih (Nat.le_of_succ_le hi) (above_insert v hx)
        (hr.of_le (Nat.le_succ _)) h₂
      refine right.bind (b := 7) le_rfl ?_
      intro z₃ h₃
      rcases h₃ with ⟨Y,hY,hy⟩ | ⟨hg,hc⟩
      · exact To.stop (.inl ⟨Y,(ext_succ v r hx Y).mpr (.inr hY),hy⟩)
      refine (restore hw v hx hr hc).map fun s hs => .inr ⟨?_,hs⟩
      rintro ⟨Y,hY,hy⟩
      rcases (ext_succ v r hx Y).mp hY with hl|hr
      · exact hf ⟨Y,hl,hy⟩
      · exact hg ⟨Y,hr,hy⟩

/-- The output resides in the rank table. Its zeros identify a minimum
set. At the other halt, every set within the budget fails. -/
def Final (es : List (Fin n × Fin n)) (k : ℕ) : Post :=
  fun z => (∃ X, Solved es X z ∧ X.card ≤ k ∧
    ∀ Y, FVS (Indexed.relation n es) Y → X.card ≤ Y.card) ∨
    z.pc = 49 ∧ z.data.regs 0 = 0 ∧
      ∀ Y : Finset (Fin n), Y.card ≤ k → ¬ FVS (Indexed.relation n es) Y

theorem next_round (hw : Bounds w n es.length) (hk : k ≤ n) (hd : d < k)
    (hz : Back es k d d n ∅ z) :
    To w z.pc z.data (Ready es k (d+1) (d+1) ∅) 5 := by
  obtain ⟨M,a,b,u,hm,rfl⟩ := hz
  refine yes (c := .eq 3 6) (j := 45) rfl rfl ?_
  refine no (c := .eq 8 7) (j := 49) rfl hd.ne ?_
  refine nextLimit rfl (hw.last.of_le (by omega)) ?_
  refine resetLimit rfl ?_
  refine jump (j := 12) rfl ?_
  exact To.stop ⟨_,_,_,_,_,hm,rfl⟩

theorem last_round (hz : Back es k k k n ∅ z) (hn : ¬Found es n k ∅) :
    To w z.pc z.data (Final es k) 2 := by
  obtain ⟨M,a,b,u,hm,rfl⟩ := hz
  refine yes (c := .eq 3 6) (j := 45) rfl rfl ?_
  refine yes (c := .eq 8 7) (j := 49) rfl rfl ?_
  exact To.stop (.inr ⟨rfl,rfl,fun Y hY hf => hn ⟨Y,(ext_full _ _).mpr hY,hf⟩⟩)

def phase (n m k : ℕ) := treeTime n m n k + 5

theorem deepen (hw : Bounds w n es.length) (hk : k ≤ n)
    (leaf : ∀ {d r X z}, Ready es k d r X z →
      To w z.pc z.data (Subtree es k d r 0 X) (treeTime n es.length 0 r))
    (hd : d ≤ k) (low : ∀ Y, FVS (Indexed.relation n es) Y → d ≤ Y.card)
    (hz : Ready es k d d ∅ z) :
    To w z.pc z.data (Final es k) (phase n es.length k * (k-d+1)) := by
  suffices aux : ∀ j, k-d = j → To w z.pc z.data (Final es k) (phase n es.length k * (j+1))
      from aux _ rfl
  intro j
  induction j using Nat.strong_induction_on generalizing d z with
  | h j ih =>
    intro he
    have h := traversal (i := n) hw leaf le_rfl (by simp [Above])
      (hw.last.of_le (by omega : d ≤ n+2+2*es.length)) hz
    have ht : treeTime n es.length n d ≤ treeTime n es.length n k :=
      Nat.mul_le_mul_left _ (leaves_mono _ hd)
    rw [Nat.mul_succ]
    refine h.bind (b := 5 + phase n es.length k * j) ?_ ?_
    · unfold phase; omega
    intro s hs
    rcases hs with ⟨Y,hY,hy⟩|⟨hn,hb⟩
    · have hsize := (ext_full _ _).mp hY
      exact To.stop (.inl ⟨Y,hy,hsize.trans hd,fun W hW => hsize.trans (low W hW)⟩)
    by_cases hh : d = k
    · subst d
      exact To.mono (by omega) (last_round hb hn)
    have hlt : d < k := by omega
    refine (next_round hw hk hlt hb).bind (b := phase n es.length k * j) le_rfl ?_
    intro s' hs'
    have h₀ : ∀ Y, FVS (Indexed.relation n es) Y → d+1 ≤ Y.card := by
      intro Y hY
      exact Nat.lt_of_not_ge fun h => hn ⟨Y,(ext_full _ _).mpr h,hY⟩
    have h' := ih (j-1) (by omega) hlt h₀ hs' (by omega)
    rwa [show j-1+1 = j by omega] at h'

end DFVS.Flat.Search
