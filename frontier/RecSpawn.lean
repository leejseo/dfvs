import RecHeader

/-! # Launching either child in the active area -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Arg Segment Layout)
open Slots (Words width BankAt GraphAt Space WritesIn Keep stride)
open LinkFlow (Keeps)
open Indexed (Mask Division)
open Induce (childKey Mem)

variable {V : Type} {key : V → ℕ} {d : Indexed.Data V}
  {A : Mask V} {p : Division V} {q j t f k e a : ℕ} {y z : Data 48} {M N : Mem}

structure Entry (q j f k : ℕ) (key : V → ℕ) (d : Indexed.Data V) (y : Data 48) : Prop
    extends Local y d q j f k where
  graph : GraphAt y.mem key d (8*q)
  words : Words (width q) y.mem

structure Context (q j f k : ℕ) (key : V → ℕ) (d : Indexed.Data V) (p : Division V) : Prop where
  valid : d.Valid
  names : Keys.Names key q
  small : d.vol ≤ q
  limit : k ≤ q
  budget : p.budget ≤ q
  space : Space (width q) q j
  size : 2 ≤ q
  pos : 0 < f
  fits : Fits (width q) f
  max : j+stride q ≤ 42*(q*q)

variable [Fintype V]

structure Waiting (q j k e a t : ℕ) (key : V → ℕ) (d : Indexed.Data V) (p : Division V)
    (A : Mask V) (M : Mem) : Prop where
  saved : Saved q j M key d p
  header : Header q j d k p e a (d.induce A).val.vs.length M
  child : GraphAt M (childKey key A) (d.induce A).val t

theorem Waiting.frame (s : Waiting q j k e a t key d p A M)
    (hn : Keys.Names key q) (hv : d.vol ≤ q) (ht : 2 ≤ q)
    (lt : j ≤ t) (ut : t ≤ j+12*q) (fr : Keep M N j (j+stride q)) :
    Waiting q j k e a t key d p A N := by
  unfold stride at fr
  exact ⟨savedFrame s.saved hn hv (fun z l => fr z (by omega) (by omega)),
    s.header.frame ht (fr.sub (by omega) (by omega)),
    graphFrame s.child (fr.sub lt (by omega)) (smallChild hv A)⟩

def spawn (b : Fin 48) (r : ℕ) :=
  ((restrict b r).seq (graph b 43 24 25)).seq down

theorem spawn_good (b : Fin 48) (r : ℕ) : (spawn b r).Good :=
  ((restrict_good _ _).seq (graph_good _ _ _ _)).seq down_good

set_option maxHeartbeats 1000000 in
theorem spawn_run (b : Fin 48) (r : ℕ) (bhi : 26 ≤ b.val)
    (hb : y.regs b = t) (hr : r ≤ 1) (lo : j+10*q ≤ t) (hi : t ≤ j+12*q)
    (h : Context q j f k key d p) (s : Frame y d q j f k p) (hw : Words (width q) y.mem)
    (sv : Saved q j y.mem key d p) (mask : BankAt y.mem key A (j+r*q))
    (he : e ≤ 2) (ha : a ≤ q) (flag : y.regs 42 = e) (prior : y.regs 38 = a) :
    ∃ z u, (spawn b r).RunsTo (width q) y z u ∧ u ≤ 67+56*d.vol ∧
      Entry q (j+stride q) (f-1) p.budget (childKey key A) (d.induce A).val z ∧
      Waiting q j k e a t key d p A z.mem ∧
      Keep y.mem z.mem (stride q) j ∧ Keep y.mem z.mem (j+3*q) (j+4*q) ∧
      Keep y.mem z.mem (j+10*q) t := by
  have room := h.space.room
  have above := h.space.above
  unfold stride at room above
  have hc := smallChild h.small A
  obtain ⟨u,_,r₁,l₁,m₁,g,n,m⟩ := restrict_run b r bhi hb hr lo hi s h.space h.names h.small hw mask sv.graph
  have s₁ := s.frame m₁.same
  obtain ⟨v,r₂,m₂,g',n',m'⟩ := moveGraph b 43 24 25 (by omega) (by decide) (by decide) (by decide)
    ((m₁.same _ bhi).trans hb) s₁.active n m m₁.words hc (room.of_le (by omega))
    (room.of_le (by omega)) (by omega) g
  have fr := m₁.same.trans m₂.same
  obtain ⟨z,r₃,loc,header,frame,words⟩ := descend (s.frame fr) h.space h.size m₂.words h.small hc
    h.fits h.limit h.budget he ha ((fr _ (by decide)).trans flag) ((fr _ (by decide)).trans prior)
    (n'.trans n) (m'.trans m)
  have stay (i : ℕ) (l : i < 8*q ∨ 8*q+2*q ≤ i) (r : i < j+4*q ∨ j+8*q ≤ i) :
      z.mem i = u.mem i := (frame i r).trans (m₂.frame i l)
  have same (i : ℕ) (l : 10*q ≤ i) (r : i < j+4*q ∨ j+8*q ≤ i) (e : i < t) :
      z.mem i = y.mem i := (stay i (by omega) r).trans (m₁.frame i (.inl e))
  refine ⟨z,_,(r₁.seq r₂).seq r₃,?_,⟨loc,graphFrame g' (frame.keep (.inl (by omega))) hc,
    words⟩,⟨savedFrame sv h.names h.small (fun i h => same i (by omega) (by omega) (by omega)),
    header,graphFrame g (fun i a _ => stay i (by omega) (by omega)) hc⟩,?_,?_,?_⟩
  · obtain ⟨l,r⟩ := RegionTest.sizes d A
    unfold graphTime Indexed.Data.vol at *
    omega
  all_goals intro i l r; unfold stride at *; exact same i (by omega) (by omega) (by omega)

def first := archive.seq (spawn 36 0)

theorem first_good : first.Good := (transfer_good _ _ _ _).seq (spawn_good _ _)

theorem first_run (h : Context q j f k key d p) (s : Frame y d q j f k p)
    (hw : Words (width q) y.mem) (sv : Store.Parent y.mem q key d p)
    (stage : y.regs 42 = 0) (prior : y.regs 38 = 0) :
    ∃ z u, first.RunsTo (width q) y z u ∧ u ≤ 150+140*d.vol ∧
      Entry q (j+stride q) (f-1) p.budget (childKey key p.A) (d.induce p.A).val z ∧
      Waiting q j k 0 0 (j+10*q) key d p p.A z.mem ∧
      Keep y.mem z.mem (stride q) j := by
  obtain ⟨v,r,m,g,_⟩ := archive_run s h.space h.valid h.names h.small hw sv
  have loc := s.frame m.same
  obtain ⟨z,_,run,le,out,hdr,kept,_⟩ := spawn_run 36 0 (by decide) loc.left (by decide)
    le_rfl (by omega) h loc m.words g (A := p.A) (by simpa using g.a)
    (by decide : 0 ≤ 2) (Nat.zero_le _) ((m.same _ (by decide)).trans stage)
    ((m.same _ (by decide)).trans prior)
  refine ⟨z,_,r.seq run,?_,out,hdr,(m.frame.keep (.inl le_rfl)).trans kept⟩
  unfold transferTime scatterTime graphTime Indexed.Data.vol at *
  omega

end DFVS.Flat.RecRAM
