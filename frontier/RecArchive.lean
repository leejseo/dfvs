import RecData

/-! # Reversible transfer of a split and its graph -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Segment)
open Slots (Words width BankAt GraphAt Space WritesIn Keep stride Snapshot)
open LinkFlow (Keeps)
open Indexed (Division)
open Induce (Mem)

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V} {p : Division V}
  {q w j s t i f k : ℕ} {y z : Data 48} {M N : Mem}

abbrev Saved (q s : ℕ) (M : Mem) (key : V → ℕ) (d : Indexed.Data V) (p : Division V) :=
  Snapshot q s M key d p []

theorem saved (h : Store.Parent M q key d p) : Saved q 0 M key d p := by
  refine ⟨h.a.read,?_,?_,?_⟩
  · rw [Nat.zero_add]; exact h.b.read
  · rw [Nat.zero_add]; exact h.s.read
  rw [Nat.zero_add,List.append_nil]; exact h.graph

theorem graphFrame (a : GraphAt M key d i) (h : Keep M N i (i+2*q)) (hv : d.vol ≤ q) :
    GraphAt N key d i :=
  Block.HoldsList.frame a fun v lo hi => h _ lo (by have := Slots.length_le key d; omega)

theorem savedFrame (a : Saved q s M key d p) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (h : ∀ v, (s ≤ v ∧ v < s+3*q) ∨ (s+8*q ≤ v ∧ v < s+10*q) → N v = M v) :
    Saved q s N key d p := by
  refine ⟨a.a.frame hn.lt ?_,a.b.frame hn.lt ?_,a.sep.frame hn.lt ?_,?_⟩
  · intro v lo hi; exact h v (by omega)
  · intro v lo hi; exact h v (by omega)
  · intro v lo hi; exact h v (by omega)
  rw [List.append_nil]
  exact graphFrame a.graph (fun v l r => h v (by omega)) hv

def transfer (a b g h : Fin 48) :=
  (((scatter g 28 a b 0 0).seq (scatter g 28 a b 1 1)).seq (scatter g 28 a b 2 2)).seq
    (graph g h 28 29)

theorem transfer_good (a b g h : Fin 48) : (transfer a b g h).Good :=
  (((scatter_good _ _ _ _ _ _).seq (scatter_good _ _ _ _ _ _)).seq (scatter_good _ _ _ _ _ _)).seq (graph_good _ _ _ _)

def transferTime (d : Indexed.Data V) := 3*scatterTime d+graphTime d

set_option maxHeartbeats 1400000 in
theorem transfer_run (a b g h : Fin 48)
    (ahi : 26 ≤ a.val) (bhi : 26 ≤ b.val) (ghi : 26 ≤ g.val) (hhi : 26 ≤ h.val)
    (ha : y.regs a = s) (hb : y.regs b = t)
    (hg : y.regs g = s+8*q) (hh : y.regs h = t+8*q)
    (l : Local y d q j f k) (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hw : Words w y.mem) (hi : Fits w (s+10*q)) (ht : Fits w (t+10*q))
    (sep : s+10*q ≤ t ∨ t+10*q ≤ s) (orig : Saved q s y.mem key d p) :
    ∃ z, (transfer a b g h).RunsTo w y z (transferTime d) ∧ Moved w y z t (t+10*q) ∧
      Saved q t z.mem key d p ∧ Keep y.mem z.mem (t+3*q) (t+8*q) := by
  obtain ⟨u,r₁,m₁,A⟩ := moveMask g 28 a b 0 0 ghi (by decide) ahi bhi hg l.n
    (by simpa using ha) (t := t) (by simpa using hb) l.volume hd hn hv hw
    (hi.of_le (by omega)) (hi.of_le (by omega)) (ht.of_le (by omega)) (by omega)
    (by omega) orig.graph orig.a
  have f₁ := m₁.same
  have p₁ := savedFrame orig hn hv (fun v l => m₁.frame v (by omega))
  obtain ⟨v,r₂,m₂,B⟩ := moveMask g 28 a b 1 1 ghi (by decide) ahi bhi
    ((f₁ _ ghi).trans hg) (l.frame f₁).n
    (by rw [f₁ _ ahi,ha,one_mul]) (t := t+q) (by rw [f₁ _ bhi,hb,one_mul])
    (l.frame f₁).volume hd hn hv m₁.words
    (hi.of_le (by omega)) (hi.of_le (by omega)) (ht.of_le (by omega)) (by omega)
    (by omega) p₁.graph p₁.b
  have f₂ := f₁.trans m₂.same
  have p₂ := savedFrame p₁ hn hv (fun i l => m₂.frame i (by omega))
  obtain ⟨x,r₃,m₃,S⟩ := moveMask g 28 a b 2 2 ghi (by decide) ahi bhi
    ((f₂ _ ghi).trans hg) (l.frame f₂).n
    (by rw [f₂ _ ahi,ha]) (t := t+2*q) (by rw [f₂ _ bhi,hb])
    (l.frame f₂).volume hd hn hv m₂.words
    (hi.of_le (by omega)) (hi.of_le (by omega)) (ht.of_le (by omega)) (by omega)
    (by omega) p₂.graph p₂.sep
  have f₃ := f₂.trans m₃.same
  have p₃ := savedFrame p₂ hn hv (fun i l => m₃.frame i (by omega))
  obtain ⟨z,r₄,m₄,G,_,_⟩ := moveGraph g h 28 29 (by omega) (by omega) (by decide) (by decide)
    ((f₃ _ ghi).trans hg) ((f₃ _ hhi).trans hh) (l.frame f₃).n (l.frame f₃).m m₃.words hv
    (hi.of_le (by omega)) (ht.of_le (by omega)) (by omega) p₃.graph
  have frame : WritesIn y.mem z.mem t (t+10*q) :=
    (((m₁.frame.widen le_rfl (by omega)).trans (m₂.frame.widen (by omega) (by omega))).trans
      (m₃.frame.widen (by omega) (by omega))).trans (m₄.frame.widen (by omega) (by omega))
  rw [transferTime,show 3*scatterTime d = scatterTime d+scatterTime d+scatterTime d by omega]
  refine ⟨z,((r₁.seq r₂).seq r₃).seq r₄,⟨f₃.trans m₄.same,m₄.words,frame⟩,
    ⟨A.frame hn.lt ?_,B.frame hn.lt ?_,S.frame hn.lt ?_,by rw [List.append_nil]; exact G⟩,
    (((m₁.frame.keep (.inr (by omega))).trans (m₂.frame.keep (.inr (by omega)))).trans
      (m₃.frame.keep (.inr (by omega)))).trans (m₄.frame.keep (.inl le_rfl))⟩
  · exact (m₂.frame.keep (.inl le_rfl)).trans
      ((m₃.frame.keep (.inl (by omega))).trans (m₄.frame.keep (.inl (by omega))))
  · exact (m₃.frame.keep (.inl (by omega))).trans (m₄.frame.keep (.inl (by omega)))
  exact m₄.frame.keep (.inl (by omega))

def archive := transfer 34 30 43 35
def restore := transfer 30 34 35 43

theorem archive_run (l : Frame y d q j f k p) (hs : Space w q j)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hw : Words w y.mem) (orig : Store.Parent y.mem q key d p) :
    ∃ z, archive.RunsTo w y z (transferTime d) ∧ Moved w y z j (j+10*q) ∧
      Saved q j z.mem key d p ∧ Keep y.mem z.mem (j+3*q) (j+8*q) := by
  have lo := hs.above
  unfold stride at lo
  exact transfer_run 34 30 43 35 (by decide) (by decide) (by decide) (by decide)
    l.zero l.start (by rw [Nat.zero_add]; exact l.active) l.parent l.toLocal hd hn hv hw
    (hs.room.of_le (by unfold stride; omega)) (hs.room.of_le (by unfold stride; omega))
    (by omega) (saved orig)

theorem restore_run (l : Frame y d q j f k p) (hs : Space w q j)
    (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hw : Words w y.mem) (orig : Saved q j y.mem key d p) :
    ∃ z, restore.RunsTo w y z (transferTime d) ∧ Moved w y z 0 (0+10*q) ∧
      Saved q 0 z.mem key d p ∧ Keep y.mem z.mem (0+3*q) (0+8*q) := by
  have lo := hs.above
  unfold stride at lo
  exact transfer_run 30 34 35 43 (by decide) (by decide) (by decide) (by decide)
    l.start l.zero l.parent (by rw [Nat.zero_add]; exact l.active) l.toLocal hd hn hv hw
    (hs.room.of_le (by unfold stride; omega)) (hs.room.of_le (by unfold stride; omega))
    (by omega) orig

end DFVS.Flat.RecRAM
