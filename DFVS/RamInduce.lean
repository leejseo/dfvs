import DFVS.RamData

/-!
# Induced graphs and lifting bit tables

Use a single filtered traversal of each address list. An address in the
child graph is the same underlying word as in its parent. The additional
membership proof is erased. To promote the result, fill a table on the
parent addresses and set every position outside the child to false.
-/
namespace DFVS.Indexed.Data
open Finset

variable {V : Type} [Fintype V] (d : Data V) (A : Mask V)

private def keepVertex (v : V) : Option ↥(read A) :=
  if h : A v then some ⟨v,(mem_read A v).mpr h⟩ else none

private def keepArc (a : V × V) : Option (↥(read A) × ↥(read A)) :=
  if h : A a.1 = true ∧ A a.2 = true then
    some (⟨a.1,(mem_read A _).mpr h.1⟩,⟨a.2,(mem_read A _).mpr h.2⟩)
  else none

def induce : Code (Data ↥(read A)) := do
  let vs ← Code.keepMap (keepVertex A) d.vs
  let es ← Code.keepMap (keepArc A) d.es
  return ⟨vs,es⟩

theorem induce_time : (d.induce A).time ≤ 16*d.vol := by
  simp only [induce,Code.time_bind,Code.time_keepMap,Code.time_pure,vol]
  omega

private theorem keepVertex_iff (v : V) (u : ↥(read A)) :
    keepVertex A v = some u ↔ v = u.val := by
  constructor
  · unfold keepVertex
    split
    · intro e; cases e; rfl
    simp
  rintro rfl
  exact (dif_pos ((mem_read A _).mp u.property))

private theorem keepArc_iff (a : V × V) (e : ↥(read A) × ↥(read A)) :
    keepArc A a = some e ↔ a = (e.1.val,e.2.val) := by
  constructor
  · unfold keepArc
    split
    · intro h; cases h; rfl
    simp
  rintro rfl
  exact dif_pos ⟨(mem_read A _).mp e.1.property,(mem_read A _).mp e.2.property⟩

theorem induce_rel :
    (d.induce A).val.rel = fun u v => d.rel u.val v.val := by
  funext u v
  exact propext (by simp [rel,induce,keepArc_iff])

theorem induce_graph : (d.induce A).val.graph = d.graph.induce (read A) := by
  unfold graph
  rw [induce_rel]
  rfl

theorem Valid.induce {d : Data V} (hd : d.Valid) (A : Mask V) : (d.induce A).val.Valid := by
  simp only [Data.induce,Code.val_bind,Code.val_pure,Code.val_keepMap]
  constructor
  · constructor
    · refine hd.verts.nodup.filterMap ?_
      intro x y u hx hy
      exact ((keepVertex_iff A x u).mp hx).trans ((keepVertex_iff A y u).mp hy).symm
    intro u
    exact List.mem_filterMap.mpr ⟨u.val,hd.verts.all _,(keepVertex_iff A _ _).mpr rfl⟩
  refine hd.arcs.filterMap ?_
  intro x y e hx hy
  exact ((keepArc_iff A x e).mp hx).trans ((keepArc_iff A y e).mp hy).symm

variable [DecidableEq V]

def promote (acc : Mask ↥(read A)) : Code (Mask V) :=
  d.materialize fun v => if h : A v then acc ⟨v,(mem_read A v).mpr h⟩ else false

theorem promote_time (acc : Mask ↥(read A)) : (d.promote A acc).time ≤ 16*d.vol := by
  rw [promote,time_materialize,vol]
  omega

theorem Valid.promote {d : Data V} (hd : d.Valid) (A : Mask V) (acc : Mask ↥(read A)) :
    read (d.promote A acc).val = Recursive.promote (q := d.graph) (read A) (read acc) := by
  rw [Data.promote,hd.materialize]
  ext v
  rw [mem_read]
  change _ ↔ v ∈ (read acc).map (Function.Embedding.subtype (fun x : V => x ∈ read A))
  rw [mem_map]
  constructor
  · intro h
    split at h
    · rename_i hv
      exact ⟨⟨v,(mem_read A v).mpr hv⟩,(mem_read acc _).mpr h,rfl⟩
    contradiction
  rintro ⟨u,hu,rfl⟩
  exact (dif_pos ((mem_read A _).mp u.property)).trans ((mem_read acc _).mp hu)

end DFVS.Indexed.Data
