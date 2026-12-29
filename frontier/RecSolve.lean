import RecStart

/-! # The recursive search after worker substitution -/
namespace DFVS.Flat.RecRAM
open Cslib.WordRAM
open Link (Segment Arg At Fixed)
open Slots (Words width)
open Induce (Mem)
open TicketPatch (joint)
variable {w q b i j u n c : ℕ} {B D : Mem}
  {x z : Data 48} {s t : State 48} {y v : Data 345}
  {Q : Program .standard 345} {worker : Segment 345}

open InitControl (task)
variable {k : ℕ} {es xs : List (Fin n × Fin n)}

theorem bits_bound (q b : ℕ) : bits q b ≤ 2*q.log2+8*b+13 := by
  unfold bits digits TicketPatch.localWidth width K
  omega

theorem root_search (hx : xs.Nodup) (h : xs.length ≤ es.length)
    (s : Entry (n+es.length+1) (Slots.stride (n+es.length+1))
      (task hx k).fuel (min k n) Fin.val (task hx k).d x) :
    let q := n+es.length+1
    ∃ z u, Visits q (min k n) inner 0 hole ⟨0,x⟩ ⟨8602,z⟩ u ∧
      u ≤ 240*(task hx k).search.time+3 ∧
      Returned q (Slots.stride q) (task hx k).fuel Fin.val (task hx k).search.val z := by
  intro q
  let t := task hx k
  have hv : t.d.vol ≤ q := by
    change (InitControl.graph xs).vol ≤ _
    simp only [InitControl.graph,Indexed.Data.vol,List.length_finRange,q]; omega
  have hn : Keys.Names (@Fin.val n) q := ⟨fun _ _ h => Fin.ext h,fun v => by unfold q; omega⟩
  have hf : t.fuel ≤ 2*q := by
    rw [show t = task hx k from rfl,InitControl.task_fuel]
    unfold InitControl.fuel q
    omega
  have pos : 0 < q := Nat.succ_pos _
  obtain ⟨z,m,run,le,out,_⟩ := execute inner_sites inner_fixed.2 t (le_refl (min k n)) hn hv
    ((min_le_right k n).trans (by unfold q; omega)) le_rfl (Slots.high pos hf) x s
  obtain ⟨last,r⟩ := finish inner_sites out pos
  exact ⟨_,_,run.seq (.code last),Nat.add_le_add_right le 3,r⟩

theorem output (im : Image (n+es.length+1) b x B D y)
    {ans : Indexed.RecControl.Answer (Fin n)}
    (r : Returned (n+es.length+1) i j Fin.val ans x) :
    Slots.answer n es.length y.mem (y.regs (upper 41)) = ans := by
  rw [im.regs,r.flag]
  apply Slots.readback
  intro a e v
  rw [im.mem,low _,r.result a e v]
  exact (Dedup.room n es.length).of_le (by omega)

set_option maxRecDepth 30000 in
theorem packed_trace {T : Relation345} (es : List (Fin n × Fin n)) (k : ℕ)
    (h : Implements T (packed worker) worker (n+es.length+1) (min k n) c) :
    let q := n+es.length+1
    let b := min k n
    ∃ z u, T (State.init (Dedup.input es k)) ⟨8910,z⟩ u ∧
      step (bits q b) (packed worker) ⟨8910,z⟩ = .halt (z.regs (upper 41)) ∧
      z.Bounded (bits q b) ∧
      Compression.Minimum (Indexed.relation n es) k
        ⟨(Slots.answer n es.length z.mem (z.regs (upper 41))).map Indexed.read,u+1⟩ ∧
      u+1 ≤ (c+2)*(2^(k*logStar k+272*(k+1))*q) := by
  intro q b
  obtain ⟨xs,hx,x,y,B,D,u,front,time,len,eq,s,clean,im,bound⟩ := start worker es k
  obtain ⟨a,t,run,price,done⟩ := root_search hx len s
  have site := packed_sites worker
  obtain ⟨z,_,_,v,go,le,out,_,bounded⟩ :=
    substitute site h (by omega) run im clean bound
  have read := output out done
  refine ⟨z,_,h.trans (h.code front) go,step_halt (s := ⟨8910,z⟩) (i := upper 41) site.last,
    bounded,Raw.minimum hx eq k read,?_⟩
  have total : u+t+1 ≤ 4*Raw.total es.length hx k := by
    simp only [Raw.total]; omega
  have l := Nat.mul_le_mul_left (c+2) (total.trans (deadline hx k len))
  apply le_trans _ l
  rw [Nat.mul_add,Nat.mul_add]
  have := Nat.le_mul_of_pos_left u (by omega : 0 < c+2)
  omega

theorem packed_solver (es : List (Fin n × Fin n)) (k : ℕ)
    (h : Callback worker (n+es.length+1) (min k n) c) :
    let q := n+es.length+1
    let b := min k n
    ∃ z u, Runs (bits q b) (packed worker) (State.init (Dedup.input es k)) ⟨8910,z⟩ u ∧
      run (bits q b) (packed worker) ((c+2)*(2^(k*logStar k+272*(k+1))*q))
        (State.init (Dedup.input es k)) = some (z.regs (upper 41),u+1) ∧
      z.Bounded (bits q b) ∧
      Compression.Minimum (Indexed.relation n es) k
        ⟨(Slots.answer n es.length z.mem (z.regs (upper 41))).map Indexed.read,u+1⟩ ∧
      u+1 ≤ (c+2)*(2^(k*logStar k+272*(k+1))*q) := by
  obtain ⟨z,u,go,stop,bound,answer,le⟩ := packed_trace es k (h.implements _)
  exact ⟨z,u,go,run_mono (Executes.of_runs go (Executes.halt stop)).run_eq le,bound,answer,le⟩

end DFVS.Flat.RecRAM
