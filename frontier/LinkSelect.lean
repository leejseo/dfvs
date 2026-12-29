import LinkSelectCall

/-! # The linked terminal selector -/
namespace DFVS.Flat.LinkSelect
open Cslib.WordRAM
open Link (Arg Layout Segment At Fixed compile loc)
open LinkPorts (Match body)
open Slots (width Words)
open Indexed (Mask diff)
open GateMachine (Bank config entry task bits)
open Induce (Mem)

def select : Segment 92 where
  size := 2*GateMachine.program.length+(call.size+1)
  code pc := compile layout pc (pc+(2*GateMachine.program.length+(call.size+1))) GateMachine.program ++
    (body call (loc pc 12)).code (loc pc 41)
  length pc := by rw [List.length_append,Link.length,Segment.length]; rfl

def program := select.close 86

theorem good : select.Good := by
  intro pc
  apply Fixed.append
  · exact ⟨Link.randFree _ _ _ GateMachine.fixed.2.1,Link.noWidth _ _ _ GateMachine.fixed.2.2⟩
  · exact LinkPorts.body_good call_good _ _

theorem fixed : Fixed program := Segment.close_fixed good 86

variable {V : Type} {d : Indexed.Data V} {key : V → ℕ} {W C L T B : Mask V}
  {y z : Data 92} {q p s w u t i j pc : ℕ} {a b : Bank} {M N : Mem}
  {Q : Program .standard 92}

structure Placed (Q : Program .standard 92) (pc : ℕ) : Prop where
  header : Link.Linked layout pc (pc+select.size) GateMachine.program Q
  worker : At Q (loc pc 41) ((body call (loc pc 12)).code (loc pc 41))

theorem place (h : At Q pc (select.code pc)) : Placed Q pc := by
  constructor
  · exact h.left.linked
  · have f := h.right
    rw [Link.length,GateMachine.fixed.1] at f
    exact f

theorem invoke (h : Placed Q pc) (r : call.RunsTo w y z t) :
    Runs w Q ⟨loc pc 41,y⟩ ⟨loc pc 12,z⟩ (t+1) := by
  have l : At Q (loc pc 41) (call.code (loc pc 41) ++ [.jump (loc pc 12)]) := h.worker
  have last := l.right.single
  rw [call.length] at last
  exact (r l.left).tail _ _ _ _ (step_jump (s := ⟨loc pc 41+call.size,z⟩) last)

theorem resume (h : Placed Q pc) (s₀ : Ready y d q T p s a)
    (hy : y.Bounded w) (hu : u ≤ w)
    (go : GateMachine.Run u (config q d T p s) i a j b t) :
    ∃ z, Runs w Q ⟨loc pc i,y⟩ ⟨loc pc j,z⟩ (2*t) ∧ Ready z d q T p s b := by
  obtain ⟨z,run,m,fr⟩ := LinkPorts.move h.header GateMachine.fixed.2.2 hu s₀.state hy go
  have keep (r : Fin 92) (hr : 87 ≤ r.val) : z.regs r = y.regs r := by
    apply fr.regs
    · change r ≠ 86; omega
    · intro i e
      have : r.val = 68+i.val := congrArg Fin.val e
      omega
  exact ⟨z,run,s₀.toInput.frame keep,m⟩

variable [Fintype V] [DecidableEq V]

theorem replay (h : Placed Q pc) (hp : p ≤ 2*q) (hw : width q ≤ w)
    (hu : u ≤ w) (hy : y.Bounded w) (s₀ : Ready y d q T p s a)
    (go : GateResident.Trace u (config q d T p s) key d W C L T i a j b t) :
    ∃ z n, Runs w Q ⟨loc pc i,y⟩ ⟨loc pc j,z⟩ n ∧ Ready z d q T p s b ∧ n ≤ 43*t := by
  induction go generalizing y with
  | run r =>
    obtain ⟨z,run,out⟩ := resume h s₀ hy hu r
    exact ⟨z,_,run,out,by omega⟩
  | call _ k _ e =>
    obtain ⟨z,n,f,out,l⟩ := call_run s₀ k hp hw hy e
    exact ⟨z,_,invoke h f,out,by simp only [config]; omega⟩
  | seq _ _ left right =>
    obtain ⟨v,_,f,rdy,le⟩ := left hy s₀
    obtain ⟨z,_,e,done,l⟩ := right (f.bounded hy) rdy
    exact ⟨z,_,f.trans e,done,by omega⟩

theorem drive (h : At Q pc (select.code pc)) (hp : p ≤ 2*q)
    (hw : bits q p j ≤ w) (hy : y.Bounded w) (s₀ : Ready y d q T p s (entry M j))
    (go : GateResident.Run q M N key d W C L T p s j) :
    ∃ z n, Runs w Q ⟨pc,y⟩ ⟨pc+select.size,z⟩ n ∧ Input z d q ∧ z.mem = N ∧
      z.regs 86 = 1 ∧ n ≤ 1290*(task d W (diff L C) T p s j).time := by
  obtain ⟨b,t,r,mem,f,le⟩ := go.trace
  have l : width q ≤ w := le_trans (le_max_left _ _) hw
  obtain ⟨z,n,run,out,cost⟩ := replay (place h) hp l hw hy s₀ r
  have close := LinkPorts.halt (place h).header out.state f w
  refine ⟨_,_,run.trans close,out.toInput.frame ?_,out.state.mem.trans mem,
    Function.update_self layout.temp 1 z.regs,by omega⟩
  intro i hi
  exact Function.update_of_ne (show i ≠ 86 by omega) 1 z.regs

theorem execute (hp : p ≤ 2*q) (hw : bits q p j ≤ w)
    (hy : y.Bounded w) (s₀ : Ready y d q T p s (entry M j))
    (go : GateResident.Run q M N key d W C L T p s j) :
    ∃ z n, Runs w program ⟨0,y⟩ ⟨0+select.size,z⟩ n ∧ z.mem = N ∧
      Slots.BankAt z.mem key (d.select T (d.test W (diff L C) T p s) j).val (7*q) ∧
      Executes w program ⟨0,y⟩ 1 (n+1) ∧ n+1 ≤ 1290*(task d W (diff L C) T p s j).time+1 := by
  have h : At program 0 (select.code 0 ++ [.halt 86]) := At.whole _
  obtain ⟨z,n,r,_,mem,f,le⟩ := drive h.left hp hw hy s₀ go
  have last := h.right.single
  rw [select.length] at last
  have halt := (step_halt (w := w) (s := ⟨0+select.size,z⟩) last).trans (congrArg Outcome.halt f)
  exact ⟨z,n,r,mem,mem.symm ▸ go.result,Executes.of_runs r (Executes.halt halt),by omega⟩

end DFVS.Flat.LinkSelect
