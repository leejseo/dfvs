import LinkWitness

/-! # Passing a subset and its current path ticket to the linked witness -/
namespace DFVS.Flat.LinkSelect
open Cslib.WordRAM
open Link (Arg Layout Segment)
open LinkPorts (Match high crop)
open Slots (width Words)
open Indexed (Mask diff)
open GateMachine (Bank config)
open Induce (Mem)

def layout : Layout 17 92 := high 68 (by decide)
def args : List (Arg 92) := [
  .const 50 0,.const 51 1,.const 52 2,.copy 53 87,.copy 54 88,.copy 55 89,
  .copy 56 77,.const 57 1,.bin .mul 58 52 56,.copy 59 80,.const 60 0,.const 61 0,
  .const 62 0,.copy 64 90,.copy 65 91,.const 66 0]

def load (y : Data 92) := crop (by decide : 66+2 ≤ 92) (Arg.eval y args)

def call := Link.call (Layout.low (by decide : 66+2 ≤ 92)) args LinkWitness.program 0 79

theorem call_good : call.Good := Link.call_good _ _ LinkWitness.fixed _ _

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W C L T B : Mask V}
  {y z : Data 92} {q p s w t : ℕ} {b : Bank} {N : Mem}

structure Input (y : Data 92) (d : Indexed.Data V) (q : ℕ) : Prop where
  volume : y.regs 87 = q
  vertices : y.regs 88 = d.vs.length
  arcs : y.regs 89 = d.es.length
  exponent : y.regs 90 = width q
  ctrl : y.regs 91 = 2*2^width q

theorem Input.frame (h : Input y d q) (f : ∀ i : Fin 92, 87 ≤ i.val → z.regs i = y.regs i) :
    Input z d q :=
  ⟨(f 87 (by decide)).trans h.volume,(f 88 (by decide)).trans h.vertices,
    (f 89 (by decide)).trans h.arcs,(f 90 (by decide)).trans h.exponent,
    (f 91 (by decide)).trans h.ctrl⟩

structure Ready (y : Data 92) (d : Indexed.Data V) (q : ℕ) (T : Mask V) (p s : ℕ) (b : Bank)
    : Prop extends Input y d q where
  state : Match layout (b.data (config q d T p s)) y

set_option maxHeartbeats 750000 in
theorem Ready.init (h : Ready y d q T p s b) (hq : 0 < q) (hp : p ≤ 2*q) (hw : width q ≤ w) :
    Arg.Safe w y args ∧ LinkPath.Ready (load y) (CutControl.config d q p true)
      (CutControl.entry b.mem p b.v) := by
  have r₉ : y.regs 77 = p := h.state.regs 9
  have r₁₂ : y.regs 80 = b.v := h.state.regs 12
  have hi := (NetMasks.room hq).mono hw
  constructor
  · simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,args,Function.update,r₉]
    repeat' first | apply And.intro | exact hi.of_le (by omega)
  refine ⟨⟨?_,rfl,h.state.mem⟩,h.exponent,h.ctrl⟩
  intro i
  fin_cases i <;>
    simp [load,crop,Layout.low,Arg.eval,Arg.value,Arg.assign,Arg.dest,args,Function.update,
      LinkPath.layout,high,CutControl.Bank.data,CutControl.entry,CutControl.config,
      h.volume,h.vertices,h.arcs,r₉,r₁₂]

private theorem same (a : GateMachine.Config) (b : Bank) (N : Mem) (v : ℕ)
    (i : Fin 17) (e : i ≠ 11) :
    (b.data a).regs i = (({b with mem := N, u := v} : Bank).data a).regs i := by
  fin_cases i <;> simp [Bank.data] at e ⊢

theorem Ready.after (h : Ready y d q T p s b) (m : z.mem = N) (v : ℕ) (r : z.regs 79 = v)
    (fr : ∀ i : Fin 92, 68 ≤ i.val → i ≠ 79 → z.regs i = y.regs i) :
    Ready z d q T p s {b with mem := N, u := v} := by
  refine ⟨h.toInput.frame (fun i hi => fr i (by omega) (by omega)),
    ?_,(fr 85 (by decide) (by decide)).trans h.state.base,m⟩
  intro i
  by_cases e : i = 11
  · subst i; exact r
  have l : (layout.reg i).val = 68+i.val := rfl
  have : layout.reg i ≠ 79 := by omega
  rw [fr _ (by omega) this,h.state.regs]
  exact same _ b N v i e

variable [Fintype V] [DecidableEq V]

theorem call_run (h : Ready y d q T p s b) (k : MaskLoad.Setup q b.mem key d)
    (hp : p ≤ 2*q) (hw : width q ≤ w) (hy : y.Bounded w)
    (e : GateResident.Witness q b.mem N key d W C L T p B b.v) :
    ∃ z n, call.RunsTo w y z n ∧
      Ready z d q T p s {b with mem := N, u :=
        (d.witness W (diff L C) T p B b.v).val.toNat} ∧
      n+2 ≤ 43*GateMachine.fee d W (diff L C) T p B b.v := by
  obtain ⟨ok,start⟩ := h.init k.hq hp hw
  have bound : (load y).Bounded w := LinkPorts.crop_bounded (by decide) hy ok
  obtain ⟨x,n,r,mem,last,le⟩ := LinkWitness.execute k hp hw bound start e
  obtain ⟨z,go,val,eq,fr⟩ := Link.native (limit := 68) (by decide : 66+2 ≤ 92)
    (by decide) (by simp [args,Arg.dest]) LinkWitness.fixed.2 ok bound
    (fun _ => rfl) rfl rfl r last 79
  refine ⟨z,_,go,h.after (eq.trans mem) _ val fr,?_⟩
  rw [Link.ticks,show args.length = 16 from rfl]
  have l : 9 ≤ GateMachine.fee d W (diff L C) T p B b.v := by unfold GateMachine.fee; omega
  omega

end DFVS.Flat.LinkSelect
