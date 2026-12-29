import WalkISAFrame

/-! # Selecting one prescribed size from either nested bank -/
namespace DFVS.Flat.WalkISA
open Cslib.WordRAM
open Link (Arg Layout Segment)
open Slots (width Words)
open Indexed (Mask)
open LinkBanks (Loc)
open LinkGate (low high Addr)
open LinkProject (copyTime)
open LinkExtract (extract good)
open Pivot (base)
open Induce (Mem)

section
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {T : Mask V}
  {q k j : ℕ} {y z : Data 48} {N : Mem}

def loadList (src : ℕ) := ((((LinkProject.copy (low src) (low 0)).seq extract).seq LinkExtract.clear).seq
    (LinkProject.copy (high 6) (low 6))).seq (LinkProject.copy (high 6) (low 7))

theorem loadList_good (src : ℕ) : (loadList src).Good :=
  ((((LinkProject.copy_good _ _).seq good).seq LinkExtract.clear_good).seq (LinkProject.copy_good _ _)).seq (LinkProject.copy_good _ _)

theorem loadList_run (src : ℕ) (bound : src ≤ 14) (s : Loc y d q k j) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (r : ThinCounter.Loaded q (src*q) y.mem N key d T) :
    ∃ z, (loadList src).RunsTo (width q) y z (74+2*GateMachine.startCost d T) ∧
      z.mem = N ∧ z.regs 47 = 12*q+(d.vs.filter T).length := by
  obtain ⟨A,B,H,L,a,l,h,m,c⟩ := r.trace
  have len := Nat.mul_le_mul_right q bound
  obtain ⟨u,send,su,mu,rfl⟩ := LinkProject.scatter (s := low src) (t := low 0) s hv hm
    (by simp [low,Addr.atQ]; omega) (by simp [low,Addr.atQ]; omega)
    (by simpa [low,Addr.atQ] using a)
  obtain ⟨v,list,sv,rfl,mv⟩ := LinkExtract.execute su hv mu l
  obtain ⟨x,wipe,sx,rfl⟩ := LinkExtract.clear_run sv hv mv h
  obtain ⟨w,init,sw,mw,rfl⟩ := LinkProject.scatter (s := high 6) (t := low 6) sx hv h.words
    (by simp [high,Addr.atQ]; omega) (by simp [low,Addr.atQ]; omega)
    (by simpa [high,low,Addr.atQ] using m)
  obtain ⟨z,last,sz,_,mem⟩ := LinkProject.scatter (s := high 6) (t := low 7) sw hv mw
    (by simp [high,Addr.atQ]; omega) (by simp [low,Addr.atQ]; omega)
    (by simpa [high,low,Addr.atQ] using c)
  refine ⟨z,?_,mem,sz.rounds⟩
  rw [show 74+2*GateMachine.startCost d T =
    copyTime d+(17+2*Reinsert.listTime d T)+(12+2*SccReset.cost d)+copyTime d+copyTime d by
      unfold copyTime GateMachine.startCost Publish.cost; omega]
  exact (((send.seq list).seq wipe).seq init).seq last

end

open GateMachine (entry bits config Bank)
open ResidentISA (Header worker worker_good)
variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {T : Mask V}
  {q s j w : ℕ} {y z : Data 108} {N : Mem}

def countArgs : List (Arg 108) := [
  .const 0 0, .const 1 1, .const 2 12, .bin .mul 2 2 94, .copy 3 105,
  .const 4 0, .const 5 0, .const 6 0, .const 7 0, .copy 8 102, .copy 9 102,
  .bin .add 10 103 1, .const 11 0, .const 12 0, .const 13 6, .bin .mul 13 13 94,
  .const 14 7, .bin .mul 14 14 94, .const 15 8, .bin .mul 15 15 94,
  .const 16 2, .bin .mul 16 16 95, .bin .add 16 15 16, .const 17 0]

def count := Link.call (Layout.low (by decide : 17+2 ≤ 108))
  countArgs ThinCounter.program 0 0

theorem count_good : count.Good := Link.call_good _ _ ThinCounter.fixed.2 _ _

set_option maxHeartbeats 1500000 in
theorem count_run [DecidableEq V] (a : Header y d q) (hv : d.vol ≤ q)
    (hs : y.regs 102 = s) (hj : y.regs 103 = j)
    (stop : y.regs 105 = 12*q+(d.vs.filter T).length)
    (hw : bits q s j ≤ w) (e : ThinCounter.Counted q y.mem N key d T s j) :
    ∃ z n, Run count w y z n ∧ z.mem = N ∧ n ≤ 26+60*(ThinCounter.task d T s j).time := by
  have hq := lt_of_lt_of_le (Nat.succ_pos _) hv
  have hi := (NetMasks.room hq).mono (le_trans (le_max_left _ _) hw)
  have rank := (GateMachine.rank_fit q s j).mono hw
  unfold Indexed.Data.vol at hv
  have ok : Arg.Safe w y countArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,Arg.assign,Arg.dest,countArgs,Function.update,
      a.volume,a.vertices,hj]
    repeat' first | apply And.intro | exact rank | exact hi.of_le (by omega)
  let b := entry y.mem j
  let c := config q d T s s
  let L := Layout.low (by decide : 17+2 ≤ 108)
  have reg (i : Fin 17) : (Arg.eval y countArgs).regs (L.reg i) = (b.data c).regs i := by
    fin_cases i <;> first | rfl | simp [b,c,entry,config,Bank.data,L,Layout.low,Arg.eval,
      Arg.assign,Arg.value,Arg.dest,countArgs,Function.update,a.volume,a.vertices,hs,hj,stop]
  obtain ⟨x,n,go,mem,endStep,le⟩ := e.trace
  have hx : (b.data c).Bounded w := ⟨fun i => (e.initial.1 i).mono hw, fun i => (e.initial.2 i).mono hw⟩
  obtain ⟨z,r,_,eq,f⟩ := Link.native (limit := 30) (by decide : 17+2 ≤ 108) (by decide)
    (by simp [countArgs,Arg.dest]) ThinCounter.fixed.2.2 ok hx reg rfl rfl
    (Runs.mono_width ThinCounter.fixed.2.2 go hw)
    (step_halt (s:=GateMachine.atPC c 40 x) (i:=1) rfl) 0
  refine ⟨z,_,⟨r,fun i h => by unfold ResidentISA.saved at h; exact f i (by omega) (by omega)⟩,
    eq.trans mem,?_⟩
  rw [Link.ticks,show countArgs.length = 24 from rfl]; omega

def thin (src : ℕ) := (worker 96 (loadList src)).seq count

theorem thin_good (src : ℕ) : (thin src).Good :=
  (worker_good _ (loadList_good src)).seq count_good

theorem thin_run [DecidableEq V] {h src : ℕ} (bound : src ≤ 14)
    (a : Header y d q) (hv : d.vol ≤ q) (hm : Words (width q) y.mem)
    (hs : y.regs 102 = s) (hj : y.regs 103 = j)
    (hw : bits q s j ≤ w) (hy : y.Bounded w)
    (e : ThinCounter.Computed q y.mem N key d T (src*q) h s j) :
    ∃ z n, Run (thin src) w y z n ∧ z.mem = N ∧ n ≤ 198+4*ThinCounter.cost d T s j := by
  have ext : width q ≤ w := le_trans (le_max_left _ _) hw
  obtain ⟨P,r,f⟩ := e.trace
  obtain ⟨ok,u⟩ := a.init hv ext rfl a.arcs
  obtain ⟨x,go,eq,st⟩ := loadList_run src bound u hv hm r
  obtain ⟨v,g,l,fr,jv⟩ := ResidentISA.worker_run (loadList_good src) ok ext hy go
  have rt : Run (worker 96 (loadList src)) w y v (24+2*(74+2*GateMachine.startCost d T)) := ⟨g,fr⟩
  have vmem : v.mem = P := l.trans eq
  rw [← vmem] at f
  obtain ⟨z,n,m,b,t⟩ := count_run (a.frame fr) hv
    ((fr 102 (by unfold ResidentISA.saved; decide)).trans hs)
    ((fr 103 (by unfold ResidentISA.saved; decide)).trans hj)
    (jv.trans st) hw f
  refine ⟨z,_,rt.seq m,b,?_⟩
  unfold ThinCounter.cost
  omega

end DFVS.Flat.WalkISA
