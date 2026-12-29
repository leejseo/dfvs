import Visit

/-! # From a split to two saved inputs and from two replies to one -/
namespace DFVS.Flat.Slots
open Cslib.WordRAM Induce Indexed.RecControl

variable {V : Type} [Fintype V] {key : V → ℕ} {d : Indexed.Data V}
  {p : Indexed.Division V} {q j k : ℕ} {M N : Mem}

/-- Both restrictions and the transfer of the parent and the two graphs
to their saved locations. Earlier live regions remain intact. -/
theorem archive (hs : Space (width q) q j) (hd : d.Valid)
    (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (h : Store.Parent M q key d p) :
    ∃ N, Path q M N [] (103*d.vol) ∧ Words (width q) N ∧
      Keep M N (stride q) j ∧
      Snapshot q j N key d p (result key d p.A ++ result key d p.B) := by
  have hl := length_le key d
  have la := result_le key d p.A
  have lb := result_le key d p.B
  have hc : 8*q+(pack key d).length+2*(pack key d).length ≤ stride q := by
    unfold stride; omega
  obtain ⟨U,T,h₁,h₂,out⟩ := Induce.children d p h.a h.b h.graph le_rfl (hs.enough.of_le hc)
  have hh := Block.HoldsList.frame h.graph (mem' := T)
    fun z _ hz => out.away _ (.inl hz)
  have G : Snapshot q 0 T key d p (result key d p.A ++ result key d p.B) := by
    have keep (u : V) (b : ℕ) (l : b ≤ 2*q) :
        T (key u+b) = M (key u+b) := out.away _ (.inl (by have := hn.lt u; omega))
    refine ⟨fun v => (keep v 0 (by omega)).trans (h.a.read v),?_,?_,?_⟩
    · rw [Nat.zero_add]
      exact fun v => (keep v q (by omega)).trans (h.b.read v)
    · rw [Nat.zero_add]
      exact fun v => (keep v (2*q) le_rfl).trans (h.s.read v)
    · rw [Nat.zero_add]
      exact hh.append out.held
  have hw : Words (width q) T := by
    apply pack_fits hm out
    intro z hz
    apply hs.small.of_le
    rcases List.mem_append.mp hz with u|u
    · exact (small (key := childKey key p.A) (q := q) (fun v => hn.lt v.val)
        (d.induce p.A).val z u).le
    · exact (small (key := childKey key p.B) (q := q) (fun v => hn.lt v.val)
        (d.induce p.B).val z u).le
  obtain ⟨N,shift,saved⟩ := G.transfer (j := j) hd hn hv
    (by simp only [List.length_append]; omega)
    (.inl (by simpa using hs.above)) (by simpa using hs.enough) hs.room
  refine ⟨N,?_,shift.run.fits hs.one hw,?_,saved⟩
  · have path := (Path.children (p := p) h₁ h₂).seq (Path.move shift.run)
    refine path.mono ?_
    simp only [price,List.length_append]
    unfold Indexed.Data.vol at *
    omega
  · intro z l r
    exact (shift.frame z (.inl r)).trans (out.away z (.inr (by rw [List.length_append]; omega)))

variable [DecidableEq V]

/-- After a successful merge the restoration program reads the union in place. -/
theorem finish (hs : Space (width q) q j) (hd : d.Valid) (hn : Keys.Names key q)
    (hv : d.vol ≤ q) (hm : Words (width q) M) (h : Store.Parent M q key d p)
    (lim : j ≤ 42*(q*q)) (k : ℕ) (hk : k ≤ q) (l : Answer ↥(Indexed.read p.A)) (r : Answer ↥(Indexed.read p.B))
    (hl : Reply M (childKey key p.A) l (3*q))
    (hr : Reply M (childKey key p.B) r (4*q)) :
    let c := d.join Indexed.oracleFree k p l r
    ∃ N, Path q M N [.join] (42*c.time) ∧ Words (width q) N ∧
      Keep M N (stride q) j ∧ Reply N key c.val (7*q) := by
  dsimp only
  by_cases hf : l = none ∨ r = none
  · obtain ⟨hval,hcost,_⟩ := Merge.failure (M := M) (R := q) (w := width q)
      (i := 8*q) d Indexed.oracleFree k p l r hf
    obtain ⟨s,go,hc,_⟩ := Merge.rejected d M (width q) q (8*q) l.isSome r.isSome (by simpa using hf)
    have le := Merge.charge_le d Indexed.oracleFree k p l r
    rw [hcost] at le
    rw [hval]
    exact ⟨M, (Path.reject go hc).mono (by omega), hm, .refl _ _ _,
      by intro _ he; contradiction⟩
  obtain ⟨x,rfl⟩ := Option.ne_none_iff_exists'.mp (fun e => hf (.inl e))
  obtain ⟨y,rfl⟩ := Option.ne_none_iff_exists'.mp (fun e => hf (.inr e))
  have h1 : Fits (width q) (8*q+2*d.vs.length) :=
    hs.enough.of_le (by unfold stride; unfold Indexed.Data.vol at hv; omega)
  obtain ⟨T,hT⟩ := Merge.merge hd hn.lt hn.inj le_rfl h1 h.graph h.a h.b h.s
    (l := x) (r := y)
    ⟨fun v => by have : childKey key p.A v < q := hn.lt _; omega,hl x rfl⟩
    ⟨fun v => by have : childKey key p.B v < q := hn.lt _; omega,hr y rfl⟩
  have hw : Words (width q) T := by
    obtain ⟨z,s,hz,_,rfl⟩ := hT.trace
    exact (Merge.bounded hm le_rfl h1 hs.one hz).2
  have hg : GraphAt T key d (8*q) :=
    h.graph.frame fun z l _ => hT.frame _ (.inr l)
  obtain ⟨N,exec,hN,keep,reply⟩ := Restoration.execute hd hv hk hn hw hg hT.union
  obtain ⟨e,tc⟩ := Merge.join_eq d Indexed.oracleFree k p x y
  rw [e,tc]
  refine ⟨N,(Path.join k hT exec).mono ?_,hN,?_,reply⟩
  · have := Restoration.charge_le d (Merge.W d p x y) k
    omega
  · intro z hz hz'
    exact (keep z hz (hz'.trans_le lim)).trans (hT.frame z (.inr (by unfold stride at hz; omega)))

end DFVS.Flat.Slots
