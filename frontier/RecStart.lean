import RecInit

/-! # Starting the combined program -/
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

theorem Image.initial (hm : y.mem = x.mem) (hr : ∀ i, y.regs (upper i) = x.regs i)
    (root : y.regs 344 = b) (hw : Words (width q) x.mem) :
    ∃ B D, Image q b x B D y := by
  let B := WorkMemory.upper (width q) x.mem
  let D := WorkMemory.upper (digits q b+1) x.mem
  have eq : WorkMemory.pair (width q) x.mem B = x.mem := (WorkMemory.split (fun _ _ => rfl)).symm
  refine ⟨B,D,hr,root,?_,fun _ => hw _,fun _ => (hw _).mono ?_⟩
  · rw [hm,joint,eq]
    exact WorkMemory.split (fun _ _ => rfl)
  unfold digits TicketPatch.localWidth; omega

theorem entrance (worker : Segment 345) :
    At (packed worker) 0 ((prepare.code 0).map (Relocate.instr upper 0 (exit 0))) ∧
      (packed worker)[307]? = some (.op (.copy 344 (upper 26))) := by
  have a : At (packed worker) 0 front := (At.whole (front ++ block 308 worker)).left
  unfold front at a
  have h := a.right.single
  rw [Nat.zero_add,List.length_map,Segment.length,prepare_size] at h
  exact ⟨a.left,h⟩

set_option maxHeartbeats 750000 in
theorem start (worker : Segment 345) (es : List (Fin n × Fin n)) (k : ℕ) :
    let q := n+es.length+1
    let b := min k n
    ∃ (xs : List (Fin n × Fin n)) (hx : xs.Nodup), ∃ x y B D u,
      let t := task hx k
      Runs (bits q b) (packed worker) (State.init (Dedup.input es k)) ⟨308,y⟩ u ∧
      u ≤ 158*q ∧ xs.length ≤ es.length ∧ (∀ e, e ∈ xs ↔ e ∈ es) ∧
      Entry q (Slots.stride q) t.fuel b Fin.val t.d x ∧ Clean q 0 x ∧
      Image q b x B D y ∧ y.Bounded (bits q b) := by
  intro q b
  obtain ⟨xs,hx,x,u,go,le,len,eq,s,clean⟩ := initial es k
  let init := Data.init (r := 345) (Dedup.input es k)
  let v := Relocate.data (embed init) x
  let y := v.set 344 b
  obtain ⟨place,op⟩ := entrance worker
  have wide := Runs.mono_width (prepare_good 0).2 go (bits_le q b)
  have run := Relocate.lift_run (Q := packed worker) (b := 0) (exit := exit 0) (embed init)
    (fun _ _ h => place h) wide
  have ident : Relocate.data (embed init) (Data.init (r := 48) (Dedup.input es k)) = init :=
    project (fun _ => rfl) rfl
  change Runs _ _ ⟨0,Relocate.data (embed init) (Data.init (r := 48) (Dedup.input es k))⟩
    ⟨307,v⟩ u at run
  rw [ident] at run
  have reg (i : Fin 48) : v.regs (upper i) = x.regs i := (embed init).get x.regs i
  have budget : v.regs (upper 26) = b := (reg _).trans s.budget
  have setBit : Next (bits q b) (packed worker) ⟨307,v⟩ ⟨308,y⟩ :=
    step_op (s := ⟨307,v⟩) op (by rw [Op.eval_copy,budget])
  have steps := run.trans (.single setBit)
  have hr (i : Fin 48) : y.regs (upper i) = x.regs i := by
    have ne : upper i ≠ 344 := by
      intro h
      have := congrArg Fin.val h
      simp only [upper] at this
      omega
    unfold y; rw [Data.set_regs,Function.update_of_ne ne,reg]
  obtain ⟨B,D,h⟩ := Image.initial (y := y) rfl hr (show y.regs 344 = b by simp [y]) clean.mem
  have hb : init.Bounded (width q) := Data.Bounded.init (Dedup.input_fits es k)
  have under := (Nat.le_add_right _ 2).trans (bits_le q b)
  have hi : init.Bounded (bits q b) := ⟨fun i => (hb.1 i).mono under,fun i => (hb.2 i).mono under⟩
  refine ⟨xs,hx,x,y,B,D,_,steps,?_,len,eq,s,clean,h,Runs.bounded steps hi⟩
  unfold q; omega

end DFVS.Flat.RecRAM
