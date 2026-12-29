import WalkISAExpand

/-! # Active terminals and the resident selector -/
namespace DFVS.Flat.WalkISA
open WalkCalls (Node)
open MaskLoad (Setup)
open Induce (Mem)
open Indexed (Code Mask State capM)
open Slots (BankAt Keep width)
open WalkState (Held Moved)
open WalkSelect (Chosen)
variable {V : Type} [DecidableEq V] [Fintype V] {q h b i : ℕ} {M N : Mem}
  {key : V → ℕ} {d : Indexed.Data V} {W L : Mask V} {x : State V} (z : Node h b i)

def pick : Job :=
  if z.a = 1 then {kind:=.take}
  else {kind:=.choose,depth:=z.bound,size:=z.size,rank:=z.split.1.val}

def selection (d : Indexed.Data V) (W L : Mask V) (x : State V) :=
  200*ThinNest.cost z.t d W z.r i + blendTime d +
  (transfer d + 1 + 300 + 86*z.queryCost d W L x (z.active d W x))

def selects := (chain z.t z.r i ++ [intersection i]) ++ [pick z]

theorem option : RamTicket.Fits h b (z.split.1.val+1) :=
  (RamTicket.option_fits z.p i ⟨z.a,z.ha⟩).2.2.down z.split.1.isLt

theorem gate_fee (d : Indexed.Data V) (W C L T : Mask V) (h b D s j : ℕ) :
    ResidentISA.gateBill d W C L T h b D s j + 2 ≤ 300 + 86*GatePool.charge d W C L T h b D s j := by
  have e := LinkStage.cost_eq d C
  simp only [ResidentISA.gateBill,GatePool.charge,GatePool.meter]
  by_cases f : (d.card T).val ≤ h ∧ D+s ≤ h+b <;>
    simp only [f,and_self,if_true,if_false,CutPath.Meter.charge,CutPath.Meter.add,GateWitness.countMeter,
    GateGuard.cost,Publish.cost,CheckMask.cost] at * <;> omega

theorem choose (k : Setup q M key d) (w : BankAt M key W (14*q)) (u : Held q M key x)
    (l : BankAt M key L (22*q)) (hh : h ≤ q) (hb : b ≤ q) (hs : (d.card W).val ≤ h) :
    ∃ N, Chosen z q M N key d W L x ∧ Batch q h b d M N (selects z) (selection z d W L x) := by
  have qq := Nat.le_mul_of_pos_left q k.hq
  obtain ⟨P,p,g⟩ := expand z k w u hh hs
  have low := p.low.sub (s:=14*q) (t:=22*q) le_rfl (by omega)
  by_cases e : z.a = 1
  · have := WalkState.big k.hq
    obtain ⟨N,t⟩ := WalkState.move (b:=0) k.hd k.hn k.hv p.output.hm p.output.hg p.result
      (.inr (by omega)) (.inr (by omega)) (by omega) (by omega)
    refine ⟨N,⟨⟨k.hd,k.hn,k.hv,t.words,t.graph⟩,low.trans (t.frame.keep (.inr (by omega))),
      p.high.trans (t.frame.keep (.inr (by omega))),?_,P,p,by rw [if_pos e]; exact t⟩,?_⟩
    · rw [Node.selected,Node.pick,if_pos e,Code.val_pure]
      exact t.result
    have send := move k.hv p.output.hm (N:=N) (key:=key) (X:=z.active d W x)
      (LinkGate.low 23) (LinkGate.low 0)
      (by simp [LinkGate.low,LinkGate.Addr.atQ]; omega)
      (by simp [LinkGate.low,LinkGate.Addr.atQ]; omega)
      (by simpa [LinkGate.low,LinkGate.Addr.atQ] using t)
    have a : Acts q h b d P N (pick z) (transfer d+1) := by
      rw [pick,if_pos e]
      exact simple send
    exact (g.seq (Batch.step a)).mono (by unfold selection; omega)
  · have hw := w.frame k.hn.lt (p.low.sub le_rfl (by omega))
    have hc := u.deleted.frame k.hn.lt (p.low.sub (by omega) (by omega))
    have hl := l.frame k.hn.lt (p.low.sub (by omega) (by omega))
    obtain ⟨N,t⟩ := GateResident.execute p.output ⟨hw,hc,hl,p.result⟩ hh hb
      z.bound z.size z.split.1.val
    refine ⟨N,⟨t.output,low.trans (t.keep.sub le_rfl (by omega)),
      p.high.trans (t.keep.sub (by unfold Slots.stride; omega) le_rfl),
      ?_,P,p,by rw [if_neg e]; exact t⟩,?_⟩
    · rw [Node.selected,Node.pick,if_neg e]
      exact t.result
    have a : Acts q h b d P N (pick z) (300 + 86*z.queryCost d W L x (z.active d W x)) := by
      rw [pick,Node.queryCost,if_neg e,if_neg e]
      intro w y width hy eq input
      subst P
      have fit : z.bound+z.size ≤ h+b → GateMachine.bits q (z.bound+z.size) z.split.1.val ≤ w :=
        fun le => digits width (by omega) (option z)
      obtain ⟨v,n,r,c,m,f⟩ := ResidentISA.gate_run
        ⟨input.toHeader,input.terminals,input.budget,input.depth,input.size,input.rank⟩
        p.output hh hb (narrow width) hy input.zero fit p.result t
      have one := ((NetMasks.room k.hq).mono (narrow width)).of_le
        (show 1 ≤ _ by have := k.hq; omega)
      obtain ⟨o,g₀,m₀⟩ := ResidentISA.close (r:=true) one r f
      refine ⟨o,_,g₀.trace,m₀.trans m,?_⟩
      exact (Nat.add_le_add_right c 2).trans (gate_fee d W x.1 L _ _ _ _ _ _)
    exact (g.seq (Batch.step a)).mono (by unfold selection; omega)

end DFVS.Flat.WalkISA
