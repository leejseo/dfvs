import LinkCall
import Raw

/-!
# A linked graph preparation segment from the standard input

Begin with the untouched Word RAM input. The first call receives the
machine's zero registers. Its returned length and three actual header
loads supply all subsequent arguments. A call to PackRoot starts at
instruction 49, after the code specific to a padded input.
-/
namespace DFVS.Flat.LinkInput
open Cslib.WordRAM
open Link (Layout Segment Arg)
open Induce (Mem)
open Slots (Words width GraphAt)
open InitControl (graph endpoints)

variable {n m k l w q : ℕ} {es xs : List (Fin n × Fin n)} {A B M : Mem}
  {y z : Data 48}

def dedup := Link.call (Layout.low (by decide : 13+2 ≤ 48)) [] Dedup.program 0 15

def readArgs : List (Arg 48) := [
  .const 16 1, .load 16 16, .const 17 2, .load 17 17, .const 18 3, .load 18 18,
  .bin .add 19 16 17, .const 20 1, .bin .add 19 19 20,
  .const 20 8, .bin .mul 20 20 19, .const 21 2, .bin .mul 21 21 16]

def copyArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.const 2 4,.bin .add 3 17 17,.bin .add 2 2 3,
  .bin .add 3 15 15,.bin .add 3 2 3,.bin .add 4 20 21,.const 5 0,.const 6 0]

def diagArgs : List (Arg 48) := [
  .const 0 0,.const 1 1,.const 2 0,.copy 3 16,.copy 4 20,.const 5 8,.const 6 0]

def copyCall := Link.call (Layout.low (by decide : 6+2 ≤ 48)) copyArgs Copy.program 0 22

def diagCall := Link.call (Layout.low (by decide : 6+2 ≤ 48)) diagArgs PackRoot.program 49 23

def pack := ((dedup.seq (Segment.assignments readArgs)).seq copyCall).seq diagCall

theorem good : pack.Good := by
  have a : dedup.Good := Link.call_good _ _ Dedup.fixed.2 _ _
  have b : copyCall.Good := Link.call_good _ _ Copy.fixed.2 _ _
  have c : diagCall.Good := Link.call_good _ _ PackRoot.fixed.2 _ _
  exact ((a.seq (Segment.assignments_good _)).seq b).seq c

theorem size : pack.size = 224 := rfl

def time (n m l : ℕ) := 14*n+20*m+38*l+72

def start (es : List (Fin n × Fin n)) (k : ℕ) : Data 48 :=
  Data.init (Dedup.input es k)

structure Header (y : Data 48) (n m k l : ℕ) : Prop where
  distinct : y.regs 15 = l
  vertices : y.regs 16 = n
  arcs : y.regs 17 = m
  budget : y.regs 18 = min k n
  volume : y.regs 19 = n+m+1
  diagonal : y.regs 20 = 8*(n+m+1)
  words : y.regs 21 = 2*n

theorem Header.frame {r : Fin 48} (h : Header y n m k l) (hr : 22 ≤ r.val)
    (away : ∀ j : Fin 48, 15 ≤ j.val → j ≠ r → z.regs j = y.regs j) :
    Header z n m k l := by
  have keep (j : Fin 48) (l : 15 ≤ j.val) (u : j.val ≤ 21) :
      z.regs j = y.regs j := away _ l (by omega)
  exact ⟨(keep 15 (by decide) (by decide)).trans h.distinct,
    (keep 16 (by decide) (by decide)).trans h.vertices,
    (keep 17 (by decide) (by decide)).trans h.arcs,
    (keep 18 (by decide) (by decide)).trans h.budget,
    (keep 19 (by decide) (by decide)).trans h.volume,
    (keep 20 (by decide) (by decide)).trans h.diagonal,
    (keep 21 (by decide) (by decide)).trans h.words⟩

theorem dedup_run (prepared : Dedup.Prepared es k xs A) :
    ∃ y, dedup.RunsTo (width (n+es.length+1)) (start es k) y
      (2*Dedup.cost es.length xs.length+2) ∧ y.regs 15 = xs.length ∧ y.mem = A := by
  let w := width (n+es.length+1)
  let x : Data 13 := Data.init (Dedup.input es k)
  have hx : x.Bounded w := Data.Bounded.init (Dedup.input_fits es k)
  obtain ⟨a,b,c,d,go⟩ := prepared.trace
  let t := Dedup.regs A n (4+2*es.length) (16*(n+es.length+1)) (4+2*es.length)
    (4+2*es.length+2*xs.length) xs.length a b c d
  have stop : step w Dedup.program ⟨29,t⟩ = .halt xs.length :=
    step_halt (s := ⟨29,t⟩) (i := 8) rfl
  obtain ⟨y,run,val,mem,_⟩ := Link.native (y := start es k) (args := []) (limit := 15)
    (by decide : 13+2 ≤ 48) (by decide) (by simp) Dedup.fixed.2.2 trivial hx
    (fun _ => rfl) rfl rfl go stop 15
  rw [Nat.sub_add_cancel (by unfold Dedup.cost; omega)] at run
  rw [Link.ticks,List.length_nil,Nat.zero_add] at run
  exact ⟨y,run,val,mem⟩

theorem read_run (h : y.regs 15 = l) (hm : y.mem 1 = n ∧ y.mem 2 = m ∧ y.mem 3 = min k n) :
    (Segment.assignments readArgs).RunsTo (width (n+m+1)) y (Arg.eval y readArgs) 13 ∧
    Header (Arg.eval y readArgs) n m k l := by
  obtain ⟨hn,hm,hk⟩ := hm
  have hi := Dedup.room n m
  have ok : Arg.Safe (width (n+m+1)) y readArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,readArgs,Arg.assign,Arg.dest,
      Function.update,hn,hm]
    all_goals repeat' first | constructor | exact hi.of_le (by omega)
  refine ⟨Segment.assign ok,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Arg.eval,Arg.assign,Arg.value,Arg.dest,readArgs,Function.update,
    h,hn,hm,hk]

theorem copy_run (h : Header y n m k xs.length) (hl : xs.length ≤ m)
    (hm : Words (width (n+m+1)) y.mem)
    (trace : Copy.Copied (width (n+m+1)) y.mem B (4+2*m)
      (8*(n+m+1)+2*n) (endpoints xs)) :
    ∃ z, copyCall.RunsTo (width (n+m+1)) y z (10+2*(12*xs.length+2)+2) ∧
      z.mem = B ∧ z.regs 22 = 8*(n+m+1)+2*n+2*xs.length ∧
      Header z n m k xs.length := by
  have hi := Dedup.room n m
  have ok : Arg.Safe (width (n+m+1)) y copyArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,copyArgs,Arg.assign,Arg.dest,Function.update,h.arcs,
      h.distinct,h.diagonal,h.words]
    all_goals repeat' first | constructor | exact hi.of_le (by omega)
  let x := (Copy.entry y.mem (4+2*m) (8*(n+m+1)+2*n) (2*xs.length)).data
  have hx : x.Bounded (width (n+m+1)) := by
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> apply hi.of_le <;> simp [x,Copy.entry,Copy.Bank.data] <;> omega
  have reg (j : Fin 6) :
      (Arg.eval y copyArgs).regs ((Layout.low (by decide : 6+2 ≤ 48)).reg j) = x.regs j := by
    fin_cases j <;> simp [x,Copy.entry,Copy.Bank.data,Layout.low,Arg.eval,Arg.assign,Arg.value,
      Arg.dest,copyArgs,Function.update,h.arcs,h.diagonal,h.words,h.distinct,two_mul]
  have base : (Arg.eval y copyArgs).regs (Layout.low (by decide : 6+2 ≤ 48)).base = 0 := rfl
  obtain ⟨last,run⟩ := trace.trace
  rw [InitControl.endpoints_length] at run
  let t := (⟨B,4+2*m+2*xs.length,4+2*m+2*xs.length,8*(n+m+1)+2*n+2*xs.length,last⟩ :
    Copy.Bank).data
  have stop : step (width (n+m+1)) Copy.program ⟨6,t⟩ = .halt (8*(n+m+1)+2*n+2*xs.length) :=
    step_halt (s := ⟨6,t⟩) (i := 4) rfl
  obtain ⟨z,steps,val,mem,away⟩ := Link.native (limit := 15) (by decide : 6+2 ≤ 48)
    (by decide) (by simp [copyArgs,Arg.dest]) Copy.fixed.2.2 ok hx reg base rfl run stop 22
  rw [show 6*(2*xs.length)+1 = 12*xs.length+1 by omega] at steps
  exact ⟨z,steps,mem,val,h.frame (by decide) away⟩

theorem diag_run (h : Header y n m k l) (hm : Words (width (n+m+1)) y.mem)
    (trace : Runs (width (n+m+1)) PackRoot.program (Raw.diagonal (n+m+1) n y.mem)
      ⟨56,(Copy.Bank.mk M n n (8*(n+m+1)+2*n) 8).data⟩ (7*n+1)) :
    ∃ z, diagCall.RunsTo (width (n+m+1)) y z (7+2*(7*n+2)+2) ∧
      z.mem = M ∧ z.regs 23 = 8*(n+m+1)+2*n ∧ z.regs 22 = y.regs 22 ∧
      Header z n m k l := by
  let w := width (n+m+1)
  let s := Raw.diagonal (n+m+1) n y.mem
  let t : State 6 := ⟨56,(Copy.Bank.mk M n n (8*(n+m+1)+2*n) 8).data⟩
  let L := Layout.low (by decide : 6+2 ≤ 48)
  have hi := Dedup.room n m
  have hx : s.data.Bounded w := by
    refine ⟨?_,hm⟩
    intro r
    fin_cases r <;> apply hi.of_le <;> simp [s,Raw.diagonal,Copy.Bank.data] <;> omega
  have ok : Arg.Safe w y diagArgs := by
    simp [Arg.Safe,Arg.safe,Arg.value,diagArgs]
    all_goals repeat' first | constructor | exact hi.of_le (by omega)
  have view : Link.View L w 0 s.data (Arg.eval y diagArgs) := by
    refine ⟨?_,rfl,fun a _ => by rw [Arg.mem,Nat.zero_add]; rfl⟩
    intro j
    fin_cases j <;> simp [s,Raw.diagonal,Copy.Bank.data,Layout.low,L,Arg.eval,Arg.assign,
      Arg.value,Arg.dest,diagArgs,Function.update,h.vertices,h.diagonal]
  have stop : step w PackRoot.program t = .halt (8*(n+m+1)+2*n) :=
    step_halt (s := t) (i := 4) rfl
  obtain ⟨z,steps,post⟩ := Link.invoke (by simp : 0+2^w ≤ 2^w) PackRoot.fixed.2.2 ok hx
    view trace stop 23
  have away (j : Fin 48) (hj : 15 ≤ j.val) (ne : j ≠ 23) : z.regs j = y.regs j := by
    apply post.away j ne
    · exact fun e => by have he := congrArg Fin.val e; simp only [L,Layout.low] at he; omega
    · exact fun u e => by have he := congrArg Fin.val e; simp only [L,Layout.low] at he; omega
    · have ha : ∀ a ∈ diagArgs, a.dest.val < 15 := by simp [diagArgs,Arg.dest]
      exact fun a h e => by have := ha a h; omega
  exact ⟨z,steps,post.native (s:=s) rfl hx trace,post.reg,away 22 (by decide) (by decide),
    h.frame (by decide) away⟩

structure Ready (es : List (Fin n × Fin n)) (k : ℕ)
    (xs : List (Fin n × Fin n)) (y : Data 48) : Prop where
  nodup : xs.Nodup
  eq : ∀ e, e ∈ xs ↔ e ∈ es
  length : xs.length ≤ es.length
  header : Header y n es.length k xs.length
  endpos : y.regs 22 = 8*(n+es.length+1)+2*n+2*xs.length
  arcpos : y.regs 23 = 8*(n+es.length+1)+2*n
  graph : GraphAt y.mem Fin.val (graph xs) (8*(n+es.length+1))
  bounded : y.Bounded (width (n+es.length+1))

theorem execute (es : List (Fin n × Fin n)) (k : ℕ) :
    ∃ xs y, pack.RunsTo (width (n+es.length+1)) (start es k) y (time n es.length xs.length) ∧
      Ready es k xs y := by
  obtain ⟨xs,A,scan,hx,he,len⟩ := Dedup.execute es k
  obtain ⟨M,built,_,hg⟩ := Raw.build len rfl scan.words scan.output
  obtain ⟨B,c,diag,_⟩ := built.trace
  obtain ⟨y,ded,val,mem⟩ := dedup_run scan
  obtain ⟨rd,hd⟩ := read_run (k := k) (n := n) (m := es.length) val (by rw [mem]; exact scan.header)
  have mu := (Arg.mem y readArgs).trans mem
  obtain ⟨z,cp,mx,addr,hz⟩ := copy_run hd len (by rw [mu]; exact scan.words)
    (B := B) (by rw [mu]; exact c)
  obtain ⟨u,dg,mu',pos,past,hu⟩ := diag_run hz
    (by rw [mx]; exact c.fits scan.words ((Dedup.room n es.length).of_le (by omega)))
    (M := M) (by rw [mx]; exact diag)
  have go := ((ded.seq rd).seq cp).seq dg
  have eq : 2*Dedup.cost es.length xs.length+2+13+(10+2*(12*xs.length+2)+2)+
      (7+2*(7*n+2)+2) = time n es.length xs.length := by unfold time Dedup.cost; omega
  rw [eq] at go
  have trace := go (Link.At.whole (pack.code 0))
  exact ⟨xs,u,go,hx,he,len,hu,past.trans addr,pos,mu'.symm ▸ hg,
    trace.bounded (Data.Bounded.init (Dedup.input_fits es k))⟩

theorem time_le (h : l ≤ m) : time n m l ≤ 72*(n+m+1) := by unfold time; omega

end DFVS.Flat.LinkInput
