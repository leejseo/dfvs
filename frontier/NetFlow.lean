import NetBuild
import FlowCall
import FlowReverse

/-!
# Forward and reverse runs in the same work area

The reverse run has budget zero. It uses a separate parent bank and a
reversed copy of the triples. It reuses both the row area and the flow
array. The original wire records remain available for the numbering.
-/
namespace DFVS.Flat.NetFlow
open Cslib.WordRAM (Fits Block)
open Cut.Net (Node Edge)
open Slots (Words GraphAt Keep width stride)
open Induce (Mem)
open Indexed (Mask)
open Pivot (base)
open NetBuild (wireBase)
open RamFlow (Banks blank)

variable {V : Type} [Fintype V] [DecidableEq V]
  {q p : ℕ} {a : V → ℕ} {d : Indexed.Data V} {M N P : Mem}
  {W S T U I D : Mask V}

def trip (q : ℕ) (a : V → ℕ) (d : Indexed.Data V)
    (g : Flow.Network (Node V) (Edge d.rel)) (M : Mem) :=
  Block.HoldsList (wireBase q) (d.wires.val.flatMap
    (NetLayout.record (NetNodes.key q a) g)) M

def diag (q : ℕ) (a : V → ℕ) (d : Indexed.Data V) (M : Mem) :=
  Block.HoldsList (base q) (Induce.words (NetNodes.key q a) (Induce.diag d.nodes.val)) M

structure Tables (q : ℕ) (M : Mem) (a : V → ℕ) (d : Indexed.Data V) (t : d.Tables) : Prop where
  flow : Block.HoldsList (base q+16*q) (d.wires.val.map t.1) M
  src : ∀ u, 0 < M (base q+20*q+NetNodes.key q a u) ↔ t.2.1 u = true
  dst : ∀ u, 0 < M (base q+24*q+NetNodes.key q a u) ↔ t.2.2 u = true

structure Forward (q : ℕ) (M P : Mem) (a : V → ℕ) (d : Indexed.Data V)
    (g : Flow.Network (Node V) (Edge d.rel)) (p k : ℕ) (ok : Bool)
    (z : Banks (Node V) (Edge d.rel)) : Prop where
  result : RamFlow.run g d.nodes.val d.wires.val (fun _ => 0) p blank = (k,.halt ok,z)
  calls : ∃ A, FlowReverse.Zeroed (width q) (base q+16*q) M A d.wires.val ∧
    FlowCall.Computed (width q) (2*q+2) (base q) (wireBase q) (base q+16*q)
      (base q+20*q) (base q+40*q) A P (NetNodes.key q a) g
      (fun _ => 0) d.nodes.val d.wires.val p k ok z

structure Backward (q : ℕ) (P N : Mem) (a : V → ℕ) (d : Indexed.Data V)
    (g : Flow.Network (Node V) (Edge d.rel)) (f : Edge d.rel → ℕ) : Prop where
  calls : ∃ Y b ok, FlowReverse.Built (width q) (wireBase q) (base q+28*q)
      P Y (NetNodes.key q a) g d.wires.val ∧
    RamFlow.run g.reverse d.nodes.val d.wires.val f 0 blank =
      (0,.halt ok,b) ∧
    FlowCall.Computed (width q) (2*q+2) (base q) (base q+28*q) (base q+16*q)
      (base q+24*q) (base q+40*q) Y N (NetNodes.key q a) g.reverse
      f d.nodes.val d.wires.val 0 0 ok b

structure Computed (q : ℕ) (M N : Mem) (a : V → ℕ) (d : Indexed.Data V)
    (W S T U : Mask V) (p : ℕ) (I D : Mask V) : Prop where
  words : Words (width q) N
  graph : GraphAt N a d (8*q)
  keep : Keep M N (stride q) (42*(q*q))
  nodes : diag q a d N
  wires : trip q a d (d.net W S T U p I D) N
  payload : ∀ t, (d.flowTables W S T U p I D).val = some t → Tables q N a d t
  trace : ∃ X P k ok z, NetBuild.Built q M X a d W S T U p I D ∧
    Forward q X P a d (d.net W S T U p I D) p k ok z ∧
    ok = (d.flowTables W S T U p I D).val.isSome ∧
    (if ok then Backward q P N a d (d.net W S T U p I D) z.flow else N = P)

omit [DecidableEq V] in
private theorem preserve (hv : d.vol ≤ q) (g : Flow.Network (Node V) (Edge d.rel))
    (hg : GraphAt M a d (8*q)) (nodes : diag q a d M) (wires : trip q a d g M)
    (fr : ∀ i, i < base q+16*q → N i = M i) :
    GraphAt N a d (8*q) ∧ Keep M N (stride q) (42*(q*q)) ∧
      diag q a d N ∧ trip q a d g N := by
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have low := Pivot.low hq
  have := (Slots.length_le a d).trans (Nat.mul_le_mul_left 2 hv)
  unfold Indexed.Data.vol at hv
  refine ⟨Block.HoldsList.frame hg (fun z _ hi => fr z (by omega)),
    fun z _ hi => fr z (by unfold base at *; omega),?_,?_⟩
  · apply Block.HoldsList.frame nodes
    intro u _ hu
    rw [NetNodes.length] at hu
    exact fr u (by omega)
  · apply Block.HoldsList.frame wires
    intro u _ hu
    rw [NetLayout.length,Indexed.Data.wires_length,wireBase] at hu
    exact fr u (by omega)

theorem executeWide (hd : d.Valid) (hn : Keys.Names a q) (hv : d.vol ≤ q) (hp : p ≤ 2*q)
    (hm : Words (width q) M) (hg : GraphAt M a d (8*q)) (W S T U I D : Mask V) :
    ∃ N, Computed q M N a d W S T U p I D := by
  let g := d.net W S T U p I D
  have hq : 0 < q := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have small := hv
  unfold Indexed.Data.vol at small
  have nv : d.nodes.val.length ≤ 2*q := by rw [Indexed.Data.nodes_length]; omega
  have nw : d.wires.val.length ≤ 4*q := by rw [Indexed.Data.wires_length]; omega
  have stop : wireBase q+3*d.wires.val.length ≤ base q+16*q := by unfold wireBase; omega
  have fit : Fits (width q) (base q+40*q+(2*q+2)+12*d.wires.val.length+d.nodes.val.length) :=
    hi.of_le (by omega)
  obtain ⟨X,x⟩ := NetBuild.executeWide hd hn hv hp hm hg W S T U I D
  obtain ⟨A,zero⟩ := FlowReverse.zero d.wires.val x.words
    (fb := base q+16*q) (hi.of_le (by omega))
  obtain ⟨_,_,an,aw⟩ := preserve (N := A) hv g x.graph x.nodes x.wires
    (fun i h => zero.frame i (.inl h))
  obtain ⟨k,ok,z,out,cert⟩ := RamFlow.run_spec g hd.nodes_enum hd.wires_enum p blank
  have names := NetNodes.names hn
  obtain ⟨P,f⟩ := FlowCall.execute names hd.nodes_enum hd.wires_enum zero.words
    an aw zero.flow (par := base q+20*q) (b := base q+40*q)
    (by omega) (by omega) (by omega) (by omega) (by omega) fit
    (hi.of_le (by omega)) (fun _ => Nat.zero_le _) out
  have forward : Forward q X P a d g p k ok z := ⟨out,A,zero,f⟩
  obtain ⟨pg,pk,pn,pw⟩ := preserve (N := P) hv g x.graph x.nodes x.wires
    (fun i h => (f.frame i (.inl h)).trans (zero.frame i (.inl h)))
  have eq := NetLayout.value d W S T U p I D
  unfold RamFlow.solveWith at eq
  rw [out] at eq
  cases ok with
  | false =>
    have none : (d.flowTables W S T U p I D).val = Option.none := eq
    exact ⟨P,f.words,pg,x.keep.trans pk,pn,pw,by simp [none],X,P,k,false,z,x,forward,
      by rw [none]; rfl,rfl⟩
  | true =>
    obtain ⟨Y,r⟩ := FlowReverse.execute f.words (g := g) (L := d.wires.val)
      (key := NetNodes.key q a) (c := wireBase q) (r := base q+28*q)
      pw (by omega) (hi.of_le (by omega))
    obtain ⟨_,_,yn,_⟩ := preserve (N := Y) hv g pg pn pw
      (fun i h => r.frame i (.inl (by omega)))
    have yf := f.flow.frame (mem' := Y) (fun i _ h => r.frame i
      (.inl (by rw [List.length_map] at h; omega)))
    obtain ⟨rows,parent,ok,rev,_⟩ := RamFlow.reach_run g.reverse hd.nodes_enum hd.wires_enum z.flow blank
    obtain ⟨_,_,cap⟩ := cert.feasible
    obtain ⟨N,b⟩ := FlowCall.execute names hd.nodes_enum hd.wires_enum r.words yn
      r.records yf (par := base q+24*q) (b := base q+40*q)
      (by omega) (by omega) (by omega) (by omega) (by omega) fit
      (hi.of_le (by omega)) cap.1 rev
    obtain ⟨ng,nk,nn,nw'⟩ := preserve (N := N) hv g pg pn pw
      (fun i h => (b.frame i (.inl h)).trans (r.frame i (.inl (by omega))))
    have ans : (d.flowTables W S T U p I D).val =
        some (z.flow,fun u => (z.parent u).isSome,fun v => (parent v).isSome) := by
      rw [eq]
      change some (z.flow,fun u => (z.parent u).isSome,
        fun v => (RamFlow.reach g.reverse d.nodes.val d.wires.val z.flow v).isSome) = _
      rw [RamFlow.reach,rev]
    refine ⟨N,b.words,ng,x.keep.trans (pk.trans nk),nn,nw',?_,X,P,k,true,z,x,forward,
      by rw [ans]; rfl,?_⟩
    · intro t h
      rw [ans] at h
      cases h
      refine ⟨b.flow,?_,b.marks⟩
      intro u
      have := names.lt u
      rw [b.frame _ (by omega),r.frame _ (.inl (by omega))]
      exact f.marks u
    · exact ⟨Y,_,ok,r,rev,b⟩

theorem execute (hd : d.Valid) (hn : Keys.Names a q) (hv : d.vol ≤ q) (hp : p ≤ q)
    (hm : Words (width q) M) (hg : GraphAt M a d (8*q)) (W S T U I D : Mask V) :
    ∃ N, Computed q M N a d W S T U p I D :=
  executeWide hd hn hv (by omega) hm hg W S T U I D

end DFVS.Flat.NetFlow
