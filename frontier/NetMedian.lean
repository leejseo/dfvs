import Residual
import MedianRead
import MedianClear
import MedianFill
import MedianScan
import MedianPair
import Pivot
import NetBuild

/-!
# Computing both median masks from the final flow and the search parents

The two reachability tests read existing parent words. The residual
component passes use a disjoint workspace and leave their ranks in
the third array read by MedianRead. Once the events are stored, the
node array can be reused for the histogram.
-/
namespace DFVS.Flat.NetMedian
open Cslib.WordRAM Cut.Net
open Induce (Mem)
open Slots (BankAt Words GraphAt Keep stride width)
open Indexed (Mask Code)

def count {V : Type} (d : Indexed.Data V) := 2*d.vs.length+2

variable {V : Type} [Fintype V] {key : V → ℕ} {M N : Mem} {d : Indexed.Data V} {q : ℕ}

def charge (d : Indexed.Data V) :=
  Residual.cost d.nodes.val d.wires.val + MedianRead.cost d +
    MedianClear.cost (count d) + MedianFill.cost d + (8*(count d+1)+2) + MedianPair.cost d

theorem charge_eq (d : Indexed.Data V) :
    charge d = 909*d.vs.length + 166*d.es.length + 303 := by
  rw [charge,Residual.cost_eq,d.nodes_length,d.wires_length]
  unfold MedianRead.cost MedianClear.cost MedianFill.cost MedianPair.cost count
  omega

variable [DecidableEq V] {g : Flow.Network (Node V) (Edge d.rel)}
  {f : Edge d.rel → ℕ} {s t : Mask (Node V)}

theorem charge_sharp (d : Indexed.Data V) (g : Flow.Network (Node V) (Edge d.rel))
    (f : Edge d.rel → ℕ) (s t : Mask (Node V)) :
    charge d ≤ 16*((d.labels g f).time+(RamMedian.program d (d.labels g f).val s t).time) := by
  rw [charge_eq,RamMedian.time_eq]
  simp only [Indexed.Data.labels,Code.time_bind,Code.time_size,Code.val_size,
    RamScc.program,RamScc.time_programFrom,d.nodes_length,d.wires_length]
  omega

theorem charge_le (d : Indexed.Data V) (g : Flow.Network (Node V) (Edge d.rel))
    (f : Edge d.rel → ℕ) (s t : Mask (Node V)) :
    charge d ≤ 32*((d.labels g f).time+(RamMedian.program d (d.labels g f).val s t).time) := by
  exact (charge_sharp d g f s t).trans (Nat.mul_le_mul_right _ (by decide))

structure Computed (q : ℕ) (M N : Mem) (key : V → ℕ) (d : Indexed.Data V)
    (g : Flow.Network (Node V) (Edge d.rel)) (f : Edge d.rel → ℕ) (s t : Mask (Node V)) : Prop where
  words : Words (width q) N
  graph : GraphAt N key d (8*q)
  keep : Keep M N (stride q) (42*(q*q))
  left : BankAt N key (RamMedian.program d (d.labels g f).val s t).val.1 0
  right : BankAt N key (RamMedian.program d (d.labels g f).val s t).val.2 q
  trace :
    let n := count d
    let r := (d.labels g f).val
    let a := RamMedian.entry n r s t
    let w := width q
    let b := Pivot.base q
    ∃ H A B C,
      Residual.Computed w (10*q) b (NetBuild.wireBase q) (b+16*q) (b+28*q) (b+48*q)
        M H (NetNodes.key q key) g f d.nodes.val d.wires.val ∧
      MedianRead.Stored w q n (b+20*q) (b+24*q) (b+48*q+6*(10*q)) H A key d r s t ∧
      MedianClear.Cleared w b n A B ∧
      MedianFill.Filled w q b n (2*q) B C key d a ∧
      MedianScan.Scanned w b n C d a ∧
      MedianPair.Written w q n (2*q) C N key d a (MedianScan.cross d n a)

theorem execute (hd : d.Valid) (hn : Keys.Names key q) (hv : d.vol ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M key d (8*q))
    (nodes : Block.HoldsList (Pivot.base q)
      (Induce.words (NetNodes.key q key) (Induce.diag d.nodes.val)) M)
    (wires : Block.HoldsList (NetBuild.wireBase q)
      (d.wires.val.flatMap (NetLayout.record (NetNodes.key q key) g)) M)
    (flow : Block.HoldsList (Pivot.base q+16*q) (d.wires.val.map f) M)
    (src : ∀ u, 0 < M (Pivot.base q+20*q+NetNodes.key q key u) ↔ s u = true)
    (dst : ∀ u, 0 < M (Pivot.base q+24*q+NetNodes.key q key u) ↔ t u = true) :
    ∃ N, Computed q M N key d g f s t := by
  let b := Pivot.base q
  let n := count d
  let r := (d.labels g f).val
  let a := RamMedian.entry n r s t
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have lo : 14*q ≤ b := Pivot.low hq
  have high : Fits (width q) (b+180*q) := NetMasks.room hq
  have lim : 8*q+(Induce.pack key d).length ≤ b := by have := Slots.length_le key d; omega
  have small := hv
  unfold Indexed.Data.vol at small
  have hn' : Keys.Names (NetNodes.key q key) (10*q) :=
    ⟨(NetNodes.names hn).inj,fun v => by have := (NetNodes.names hn).lt v; omega⟩
  have nums : d.nodes.val.length+2*d.wires.val.length+1 ≤ 10*q := by
    rw [d.nodes_length,d.wires_length]; omega
  have ll : NetBuild.wireBase q = b+4*q := rfl
  have nl := d.nodes_length
  have wl := d.wires_length
  obtain ⟨H,res⟩ := Residual.execute (i := b) (j := b+28*q) (b := b+48*q)
    (fb := b+16*q) (c := NetBuild.wireBase q) (g := g) (f := f)
    hd.nodes_enum hd.wires_enum hn' nums hm (by omega) (by omega) (by omega)
    (by omega) (high.of_le (by omega)) nodes wires flow
  have gh : GraphAt H key d (8*q) :=
    Block.HoldsList.frame hg (fun z _ hi => res.frame z (.inl (by omega)))
  have hs (v : V) : 0 < H (b+20*q+key v) ↔ s (orig v) = true := by
    rw [res.frame _ (.inl (by have := hn.lt v; omega))]
    exact src (orig v)
  have ht (v : V) : 0 < H (b+24*q+key v) ↔ t (orig v) = true := by
    rw [res.frame _ (.inl (by have := hn.lt v; omega))]
    exact dst (orig v)
  have rank (v : V) : H (b+48*q+6*(10*q)+key v) = r (orig v)+1 := by
    simp only [r,Indexed.Data.labels,Code.val_bind,Code.val_size]
    exact res.ranks (orig v)
  have hr (v : V) : r (orig v) < n := by
    obtain ⟨z,hz⟩ := hd.labels g f
    rw [show r = z.rank from hz,show n = 2*d.vs.length+2 from rfl,hd.verts.length,← node_count]
    exact z.small _
  have ns : n+1 ≤ 3*q := by unfold n count; omega
  have hw : Fits (width q) (14*q) := high.of_le (by omega)
  have he : Fits (width q) (n+1) := hw.of_le (by omega)
  have top : Fits (width q) (b+n+1) := high.of_le (by omega)
  obtain ⟨A,events⟩ := MedianRead.execute (sb := b+20*q) (tb := b+24*q)
    (rb := b+48*q+6*(10*q)) (n := n) hd hn hv res.words gh (by omega) (by omega) (by omega)
    (high.of_le (by omega)) (high.of_le (by omega)) (high.of_le (by omega)) r s t hr hs ht rank he
  obtain ⟨B,clear⟩ := MedianClear.execute events.words top
  have gb : GraphAt B key d (8*q) := Block.HoldsList.frame gh (fun z l h =>
    (clear.frame z (.inl (by omega))).trans (events.frame z (.inr (by omega))))
  have ab : ∀ v, B (key v+2*q) = a v := fun v =>
    (clear.frame _ (.inl (by have := hn.lt v; omega))).trans (events.read v)
  obtain ⟨C,fill⟩ := MedianFill.execute hd hn hv clear.words gb ab (by omega) lo top clear.zero
  have gc : GraphAt C key d (8*q) := Block.HoldsList.frame gb
    (fun z _ hi => fill.frame z (.inl (by omega)))
  have ac : ∀ v, C (key v+2*q) = a v := fun v =>
    (fill.frame _ (.inl (by have := hn.lt v; omega))).trans (ab v)
  have scan := MedianScan.execute hv fill.words lo top fill.bins
  obtain ⟨N,pair⟩ := MedianPair.execute hd hn hv fill.words gc ac le_rfl (by omega)
    hw he events.bound (MedianScan.cross d n a) scan.bound
  have eq := MedianScan.pair_eq hd r s t
  simp only [MedianScan.decode_cross] at eq
  refine ⟨N,pair.words,pair.graph,?_,?_,?_,H,A,B,C,res,events,clear,fill,scan,pair⟩
  · have keep : 42*(q*q) ≤ b := by unfold b Pivot.base; omega
    exact (res.frame.keep (.inl (by omega))).trans
      ((events.frame.keep (.inr (by unfold stride; omega))).trans
        ((clear.frame.keep (.inl keep)).trans ((fill.frame.keep (.inl keep)).trans
          (pair.frame.keep (.inr (by unfold stride; omega))))))
  · rw [← eq]; exact pair.left
  · rw [← eq]; exact pair.right

end DFVS.Flat.NetMedian
