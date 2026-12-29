import LinkReserve

/-! # A single standard program for selection, including both transfers -/
namespace DFVS.Flat.LinkSelect
open Cslib.WordRAM
open Link (Arg Segment At)
open Slots (width Words)
open Indexed (Mask diff)
open GateMachine (Bank bits entry config)
open Induce (Mem)

def start : List (Arg 92) := [
  .const 68 0,.const 69 1,.const 70 12,.bin .mul 70 70 87,
  .const 72 0,.const 73 0,.const 74 0,.const 75 0,.bin .add 78 78 69,
  .const 79 0,.const 80 0,.const 81 6,.bin .mul 81 81 87,
  .const 82 7,.bin .mul 82 82 87,.const 83 8,.bin .mul 83 83 87,
  .const 84 2,.bin .mul 84 84 88,.bin .add 84 83 84,.const 85 0]

def openList := prepare.seq (Segment.assignments start)
def selector := openList.seq (select.seq returnAnswer)
def full := selector.close 86

theorem selector_good : selector.Good :=
  (prepare_good.seq (Segment.assignments_good _)).seq (good.seq return_good)

theorem full_fixed : Link.Fixed full := Segment.close_fixed selector_good 86

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W C L T : Mask V}
  {y z : Data 92} {q p s w j pc : ℕ} {N : Mem} {Q : Program .standard 92}

set_option maxHeartbeats 1400000 in
theorem initRun (a : Raw y d q p s j) (hv : d.vol ≤ q)
    (hw : bits q p j ≤ w) (last : y.regs 71 = 12*q+(d.vs.filter T).length) :
    Arg.Safe w y start ∧ Ready (Arg.eval y start) d q T p s (entry y.mem j) := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := (NetMasks.room hq).mono (le_trans (le_max_left _ _) hw)
  have hj := (GateMachine.rank_fit q p j).mono hw
  unfold Indexed.Data.vol at hv
  constructor
  · simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,start,Function.update,
      a.volume,a.vertices,a.rank]
    repeat' first | apply And.intro | exact hj | exact hi.of_le (by omega)
  refine ⟨a.toInput.frame (fun i hi => Arg.away _ _ _ (by simp [start,Arg.dest]; omega)),?_,rfl,
    Arg.mem y start⟩
  intro i
  fin_cases i <;> simp [Bank.data,entry,config,layout,LinkPorts.high,start,Arg.eval,
    Arg.value,Arg.dest,Arg.assign,Function.update,a.volume,a.vertices,a.rank,
    a.budget,a.target,last]

theorem setup (a : Raw y d q p s j) (hv : d.vol ≤ q)
    (hw : bits q p j ≤ w) (hy : y.Bounded w) (hm : Words (width q) y.mem)
    (e : GateResident.Prepared q y.mem N key d T) :
    ∃ z, openList.RunsTo w y z (192+4*GateMachine.startCost d T) ∧
      Ready z d q T p s (entry N j) := by
  obtain ⟨x,h,rfl,b,f⟩ := prepare_run a hv hm (le_trans (le_max_left _ _) hw) hy e
  obtain ⟨ok,r⟩ := initRun b hv hw f
  refine ⟨_,?_,r⟩
  rw [show 192+4*GateMachine.startCost d T = 171+4*GateMachine.startCost d T+start.length by
    rw [show start.length = 21 from rfl]; omega]
  exact h.seq (Segment.assign ok)

private theorem triple {x y z u : Data 92} {A B D : Segment 92} {i j k : ℕ}
    (f : Runs w Q ⟨pc,x⟩ ⟨pc+A.size,y⟩ i)
    (g : Runs w Q ⟨pc+A.size,y⟩ ⟨pc+A.size+B.size,z⟩ j)
    (e : Runs w Q ⟨pc+A.size+B.size,z⟩ ⟨pc+A.size+B.size+D.size,u⟩ k) :
    Runs w Q ⟨pc,x⟩ ⟨pc+(A.seq (B.seq D)).size,u⟩ (i+j+k) := by
  change Runs _ _ _ ⟨pc+(A.size+(B.size+D.size)),u⟩ _
  rw [← Nat.add_assoc,← Nat.add_assoc]
  exact (f.trans g).trans e

variable [Fintype V] [DecidableEq V]

theorem run (h : At Q pc (selector.code pc)) (a : Raw y d q p s j) (hv : d.vol ≤ q)
    (hp : p ≤ 2*q) (hw : bits q p j ≤ w) (hy : y.Bounded w) (hm : Words (width q) y.mem)
    (e : GateResident.Selected q y.mem N key d W C L T p s j) :
    ∃ z n, Runs w Q ⟨pc,y⟩ ⟨pc+selector.size,z⟩ n ∧ z.mem = N ∧ z.regs 86 = 1 ∧
      Slots.BankAt N key (d.select T (d.test W (diff L C) T p s) j).val 0 ∧
      n+1 ≤ 43*GateMachine.cost d W (diff L C) T p s j := by
  obtain ⟨X,Y,e₁,e₂,e₃⟩ := e
  obtain ⟨left,m⟩ := Segment.split (A := openList) (B := select.seq returnAnswer) h
  obtain ⟨mid,right⟩ := Segment.split m
  obtain ⟨x,b,rdy⟩ := setup a hv hw hy hm e₁
  have f := b left
  obtain ⟨u,t,g,r,rfl,reg,le⟩ := drive mid hp hw (f.bounded hy) rdy e₂
  obtain ⟨z,l,mem,flag⟩ := return_run r hv e₂.words (le_trans (le_max_left _ _) hw)
    (g.bounded (f.bounded hy)) e₃
  have work := triple (A := openList) (B := select) (D := returnAnswer) f g (l right)
  refine ⟨z,_,work,mem,flag.trans reg,e₃.written,?_⟩
  unfold GateMachine.cost GateMachine.startCost SccReset.cost Publish.cost Reinsert.listTime
  omega

end DFVS.Flat.LinkSelect
