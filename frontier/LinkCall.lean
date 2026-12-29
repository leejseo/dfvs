import LinkArgs

/-!
# Composing calls and forwarding return words

Each call emits assignments followed by a direct jump into its linked
worker. A worker halt transfers control to an explicit copy to the
chosen result register. The next segment starts on the following
instruction. The code is relocatable, including when segments are
composed repeatedly or followed by a new continuation.
-/
namespace DFVS.Flat.Link
open Cslib.WordRAM

variable {r R w W off pc n v : ℕ} {L : Layout r R}
  {P : Program .standard r} {Q : Program .standard R} {s t : State r}
  {y z : Data R} {args : List (Arg R)} {out : Fin R}

def Fixed (P : Program .standard r) := P.IsRandFree ∧ ¬P.ReadsWidth

theorem Fixed.append {P Q : Program .standard r} (h : Fixed P) (k : Fixed Q) :
    Fixed (P ++ Q) := by
  constructor
  · intro i hi
    exact (List.mem_append.mp hi).elim (h.1 i) (k.1 i)
  rintro ⟨i,hi,hread⟩
  exact (List.mem_append.mp hi).elim (fun a => h.2 ⟨_,a,hread⟩) (fun a => k.2 ⟨_,a,hread⟩)

structure Segment (R : ℕ) where
  size : ℕ
  code : ℕ → Program .standard R
  length : ∀ pc, (code pc).length = size

namespace Segment
variable {A B : Segment R}

def seq (A B : Segment R) : Segment R where
  size := A.size + B.size
  code pc := A.code pc ++ B.code (pc+A.size)
  length pc := by rw [List.length_append,A.length,B.length]

def Good (A : Segment R) := ∀ pc, Fixed (A.code pc)

theorem Good.seq (a : A.Good) (b : B.Good) : (A.seq B).Good :=
  fun pc => (a pc).append (b _)

theorem split (h : At Q pc ((A.seq B).code pc)) :
    At Q pc (A.code pc) ∧ At Q (pc+A.size) (B.code (pc+A.size)) := by
  change At Q pc (_ ++ _) at h
  exact ⟨h.left,by simpa only [A.length] using h.right⟩

/-- A segment specification uniform over the placement and caller. -/
def RunsTo (A : Segment R) (W : ℕ) (y z : Data R) (n : ℕ) :=
  ∀ ⦃Q : Program .standard R⦄ ⦃pc : ℕ⦄, At Q pc (A.code pc) →
    Runs W Q ⟨pc,y⟩ ⟨pc+A.size,z⟩ n

theorem RunsTo.seq {m : ℕ} {u : Data R} (a : A.RunsTo W y z n) (b : B.RunsTo W z u m) :
    (A.seq B).RunsTo W y u (n+m) := by
  intro Q pc h
  obtain ⟨ha,hb⟩ := split h
  change Runs _ _ _ ⟨pc+(A.size+B.size),u⟩ _
  rw [← Nat.add_assoc]
  exact (a ha).trans (b hb)

def assignments (l : List (Arg R)) : Segment R :=
  ⟨l.length,fun _ => Arg.code l,fun _ => Arg.length l⟩

theorem assignments_good (l : List (Arg R)) : (assignments l).Good := fun _ => Arg.fixed _

theorem assign (h : Arg.Safe W y args) :
    (assignments args).RunsTo W y (Arg.eval y args) args.length :=
  fun _ _ atPC => Arg.run atPC h

def close (A : Segment R) (out : Fin R) := A.code 0 ++ [.halt out]

theorem close_fixed (ha : A.Good) (out : Fin R) : Fixed (A.close out) := by
  apply (ha 0).append
  simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth]

theorem RunsTo.close (a : A.RunsTo W y z n) (out : Fin R) :
    Executes W (A.close out) ⟨0,y⟩ (z.regs out) (n+1) := by
  have block : At (A.close out) 0 (A.code 0 ++ [.halt out]) := At.whole _
  have last := block.right.single
  rw [A.length] at last
  exact Executes.of_runs (a block.left) (Executes.halt
    (step_halt (s := ⟨0+A.size,z⟩) (i := out) last))

end Segment

def call (L : Layout r R) (args : List (Arg R)) (P : Program .standard r)
    (entry : ℕ) (out : Fin R) : Segment R where
  size := args.length + 2*P.length + 2
  code pc :=
    let first := pc+args.length+1
    Arg.code args ++ [.jump (loc first entry)] ++ compile L first (first+2*P.length) P ++
      [.op (.copy out L.temp)]
  length pc := by simp [length]; omega

theorem call_good (L : Layout r R) (args : List (Arg R)) (hp : Fixed P)
    (entry : ℕ) (out : Fin R) : (call L args P entry out).Good := by
  intro pc
  let start := pc+args.length+1
  have j : Fixed (r := R) [.jump (loc start entry)] := by
    simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth]
  have block : Fixed (compile L start (start+2*P.length) P) :=
    ⟨randFree _ _ _ hp.1,noWidth _ _ _ hp.2⟩
  have save : Fixed (r := R) [.op (.copy out L.temp)] := by
    simp [Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]
  exact (((show Fixed (Arg.code args) from Arg.fixed _).append j).append block).append save

/-- The time of a call includes a direct jump to the worker's entry
and a move from its return register to the named result register. -/
def ticks (args : List (Arg R)) (n : ℕ) := args.length+2*n+2

/-- This relation gives the state at return and just after forwarding.
The former retains the worker's register image even if the subsequent
copy deliberately overwrites one of the registers in that image. -/
structure Return (L : Layout r R) (args : List (Arg R)) (out : Fin R)
    (w off : ℕ) (y : Data R) (t : Data r) (v : ℕ) (z : Data R) : Prop where
  reg : z.regs out = v
  data : ∃ m, View L w off t m ∧ Frame L w off (Arg.eval y args) m ∧
    m.regs L.temp = v ∧ z = m.set out v

theorem Return.away {x : Data r} (h : Return L args out w off y x v z) (i : Fin R)
    (ho : i ≠ out) (ht : i ≠ L.temp) (hr : ∀ j, i ≠ L.reg j) (ha : ∀ a ∈ args, i ≠ a.dest) :
    z.regs i = y.regs i := by
  obtain ⟨m,_,fr,_,rfl⟩ := h.data
  rw [Data.set_regs,Function.update_of_ne ho,fr.regs i ht hr,Arg.away _ _ _ ha]

theorem Return.mem {x : Data r} (h : Return L args out w off y x v z)
    (i : ℕ) (hi : i < off ∨ off+2^w ≤ i) : z.mem i = y.mem i := by
  obtain ⟨m,_,fr,_,rfl⟩ := h.data
  rw [Data.set_mem,fr.mem _ hi,Arg.mem]

theorem Return.words {x : Data r} (h : Return L args out w off y x v z)
    (i : ℕ) (hi : Fits w i) : z.mem (off+i) = x.mem i := by
  obtain ⟨m,hv,_,_,rfl⟩ := h.data
  exact hv.mem i hi

theorem Return.native (h : Return L args out w 0 y t.data v z)
    (hm : y.mem = s.data.mem) (hx : s.data.Bounded w) (go : Runs w P s t n) :
    z.mem = t.data.mem := by
  obtain ⟨m,hv,fr,_,rfl⟩ := h.data
  funext i
  simpa using fr.full hx go (fun a => by simp [hm]) hv i

theorem invoke (room : off+2^w ≤ 2^W) (hp : ¬P.ReadsWidth)
    (ok : Arg.Safe W y args) (hx : s.data.Bounded w)
    (hy : View L w off s.data (Arg.eval y args))
    (go : Runs w P s t n) (stop : step w P t = .halt v) (out : Fin R) :
    ∃ z, (call L args P s.pc out).RunsTo W y z (ticks args (n+1)) ∧
      Return L args out w off y t.data v z := by
  let start := args.length+1
  let ret := start+2*P.length
  have isolated := Linked.append L P
    (Arg.code args ++ [.jump (loc start s.pc)]) [] ret
  rw [List.length_append,Arg.length,List.length_singleton,List.append_nil] at isolated
  obtain ⟨m,steps,hreg,hv,fr⟩ := isolated.terminal room hp hx hy go stop
  refine ⟨m.set out v,?_,by simp,⟨m,hv,fr,hreg,rfl⟩⟩
  intro Q pc atPC
  let b := pc+args.length+1
  let k := b+2*P.length
  change At Q pc (((Arg.code args ++ [.jump (loc b s.pc)]) ++ compile L b k P) ++
    [.op (.copy out L.temp)]) at atPC
  have entry := atPC.left.left.right.single
  rw [Arg.length] at entry
  have block := atPC.left.right
  rw [List.length_append,Arg.length,List.length_singleton] at block
  have linked : Linked L b k P Q := by
    rw [← Nat.add_assoc] at block
    exact block.linked
  have leave := atPC.right.single
  rw [List.length_append,List.length_append,Arg.length,List.length_singleton,length] at leave
  have argsRun := Arg.run atPC.left.left.left ok
  have jump : Next W Q ⟨pc+args.length,Arg.eval y args⟩ ⟨loc b s.pc,Arg.eval y args⟩ :=
    step_jump (s := ⟨pc+args.length,Arg.eval y args⟩) entry
  obtain ⟨m',work,hreg',hv',fr'⟩ := linked.terminal room hp hx hy go stop
  have eq : m' = m := by
    apply Data.ext
    · funext i
      by_cases hi : i = L.temp
      · subst i; exact hreg'.trans hreg.symm
      by_cases h : ∃ j, i = L.reg j
      · obtain ⟨j,rfl⟩ := h
        exact (hv'.regs j).trans (hv.regs j).symm
      exact (fr'.regs i hi (fun j h' => h ⟨j,h'⟩)).trans
        (fr.regs i hi (fun j h' => h ⟨j,h'⟩)).symm
    · funext i
      by_cases hi : i < off ∨ off+2^w ≤ i
      · exact (fr'.mem i hi).trans (fr.mem i hi).symm
      have hf : Fits w (i-off) := by unfold Fits; omega
      rw [← (show off+(i-off) = i by omega)]
      exact (hv'.mem _ hf).trans (hv.mem _ hf).symm
  subst m'
  have hp' : Q[k]? = some (.op (.copy out L.temp)) := by
    rw [show k = pc+(args.length+1+2*P.length) by unfold k b; omega]
    exact leave
  have copy : Next W Q ⟨k,m⟩ ⟨k+1,m.set out v⟩ := by
    apply step_op (s := ⟨k,m⟩) hp'
    rw [Op.eval_copy,hreg]
  have run := ((argsRun.trans (.single jump)).trans work).trans (.single copy)
  change Runs W Q _ ⟨pc+(args.length+2*P.length+2),_⟩ _
  rw [show pc+(args.length+2*P.length+2) = k+1 by unfold k b; omega,
    show ticks args (n+1) = args.length+1+2*(n+1)+1 by unfold ticks; omega]
  exact run


/-- A common case uses the entire physical memory without translation,
with the worker registers followed by the two reserved registers.
All assignments target registers below the supplied threshold. -/
theorem native {x : Data r} {limit : ℕ} (h : r+2 ≤ R) (hl : r+2 ≤ limit)
    (ha : ∀ a ∈ args, a.dest.val < limit)
    (hp : ¬P.ReadsWidth) (ok : Arg.Safe W y args) (hx : x.Bounded W)
    (hr : ∀ i, (Arg.eval y args).regs ((Layout.low h).reg i) = x.regs i)
    (hb : (Arg.eval y args).regs (Layout.low h).base = 0)
    (hm : y.mem = x.mem) (go : Runs W P ⟨0,x⟩ t n) (stop : step W P t = .halt v)
    (out : Fin R) :
    ∃ z, (call (Layout.low h) args P 0 out).RunsTo W y z (ticks args (n+1)) ∧
      z.regs out = v ∧ z.mem = t.data.mem ∧
      ∀ i, limit ≤ i.val → i ≠ out → z.regs i = y.regs i := by
  have view : View (Layout.low h) W 0 x (Arg.eval y args) :=
    ⟨hr,hb,fun i _ => by simp [hm]⟩
  obtain ⟨z,r,post⟩ := invoke (by simp : 0+2^W ≤ 2^W) hp ok hx view go stop out
  refine ⟨z,r,post.reg,post.native hm hx go,?_⟩
  intro i hi ne
  apply post.away i ne
  · exact fun e => by have he := congrArg Fin.val e; simp only [Layout.low] at he; omega
  · exact fun j e => by have he := congrArg Fin.val e; simp only [Layout.low] at he; omega
  · exact fun a h e => by have := ha a h; omega

end DFVS.Flat.Link
