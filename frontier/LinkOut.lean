import LinkForward

/-!
# The augmented flow and its return flag

The initial flow and the search both start on the actual network
constructor's output. On success the parent bank and flow array are
available for the reverse reachability call.
-/
namespace DFVS.Flat.LinkForward
open Cslib.WordRAM
open Cut.Net (Node Edge)
open Slots (BankAt Words width GraphAt)
open Indexed (Mask)
open LinkBanks (Loc StateAt)
open Pivot (base)
open NetBuild (wireBase)
open Induce (Mem)
open RamFlow (Banks blank)

variable {V : Type} [Fintype V] [DecidableEq V] {d : Indexed.Data V}
  {key : V → ℕ} {W S T U I D : Mask V} {q k j : ℕ} {x y z : Data 48}

structure Result (y z : Data 48) (d : Indexed.Data V) (key : V → ℕ)
    (q k j : ℕ) (W S T U I D : Mask V) : Prop where
  out : StateAt z d key q k j
  pos : Positioned z d q k
  flag : z.regs 25 = (d.flowTables W S T U k I D).val.isSome.toNat
  nodes : NetFlow.diag q key d z.mem
  wires : NetFlow.trip q key d (d.net W S T U k I D) z.mem
  frame : Slots.WritesIn y.mem z.mem (base q+16*q) (base q+180*q)
  calls : ∃ u a, NetFlow.Forward q y.mem z.mem key d (d.net W S T U k I D)
    k u (d.flowTables W S T U k I D).val.isSome a ∧
    (∀ e, a.flow e ≤ (d.net W S T U k I D).cap e)

open private NetFlow.preserve from NetFlow in
theorem execute (s : LinkWires.Built x y d key q k j W S T U I D) (hd : d.Valid)
    (hn : Keys.Names key q) (hv : d.vol ≤ q) (hk : k ≤ q) :
    ∃ z t, forward.RunsTo (width q) y z t ∧ t ≤ cost d k ∧ Result y z d key q k j W S T U I D := by
  let g := d.net W S T U k I D
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi : Fits (width q) (base q+180*q) := NetMasks.room hq
  have small := hv
  unfold Indexed.Data.vol at small
  have nv : d.nodes.val.length ≤ 2*q := by rw [Indexed.Data.nodes_length]; omega
  have nw : d.wires.val.length ≤ 4*q := by rw [Indexed.Data.wires_length]; omega
  have edge : wireBase q+3*d.wires.val.length ≤ base q+16*q := by unfold wireBase; omega
  have fit : Fits (width q) (base q+40*q+(2*q+2)+12*d.wires.val.length+d.nodes.val.length) :=
    hi.of_le (by omega)
  obtain ⟨A,zero⟩ := FlowReverse.zero d.wires.val s.out.words
    (fb := base q+16*q) (hi.of_le (by omega))
  obtain ⟨_,_,an,aw⟩ := NetFlow.preserve (N := A) hv g s.out.graph s.nodes s.wires
    (fun i h => zero.frame i (.inl h))
  obtain ⟨u,ok,z,out,cert⟩ := RamFlow.run_spec g hd.nodes_enum hd.wires_enum k blank
  obtain ⟨P,f⟩ := FlowCall.execute (NetNodes.names hn) hd.nodes_enum hd.wires_enum zero.words
    an aw zero.flow (par := base q+20*q) (b := base q+40*q)
    (by omega) (by omega) (by omega) (by omega) (by omega) fit
    (hi.of_le (by omega)) (fun _ => Nat.zero_le _) out
  have r : NetFlow.Forward q y.mem P key d g k u ok z := ⟨out,A,zero,f⟩
  obtain ⟨m,t,run,le,mem,loc,pos,val⟩ := simulate s hv r
  subst P
  have frame : Slots.WritesIn y.mem m.mem (base q+16*q) (base q+180*q) := by
    intro i hh
    exact (f.frame i (by omega)).trans (zero.frame i (by omega))
  obtain ⟨pg,_,pn,pw⟩ := NetFlow.preserve (N := m.mem) hv g s.out.graph s.nodes s.wires
    (fun i h => frame i (.inl h))
  have eq : (d.flowTables W S T U k I D).val.isSome = ok := by
    rw [NetLayout.value,RamFlow.solveWith,out]
    cases ok <;> rfl
  obtain ⟨_,_,cap⟩ := cert.feasible
  refine ⟨m,t,run,le,⟨loc,f.words,pg⟩,pos,val.trans (congrArg Bool.toNat eq.symm),
    pn,pw,frame,u,z,?_,cap.1⟩
  rw [eq]
  exact r

theorem time_le (d : Indexed.Data V) (k : ℕ) (W S T U I D : Mask V) :
    cost d k ≤ 80*(d.flowTables W S T U k I D).time+90 := by
  have low := NetLayout.lower d W S T U k I D
  have high := FlowCall.cost_le d.nodes.val d.wires.val k
  rw [NetLayout.clock] at low
  rw [cost,FlowReverse.zeroCost_eq]
  omega

end DFVS.Flat.LinkForward
