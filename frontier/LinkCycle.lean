import LinkVisits

/-! # Linking the seven carry registers to the 48-register trial -/
namespace DFVS.Flat.LinkCarry
open Cslib.WordRAM
open Link (At Segment Layout Frame View loc)
open LinkTrial (trial Header)
open Slots (width Words)
open WorkMemory (pair)
open Induce (Mem)
open Indexed (Mask)

def layout : Layout 7 48 where
  reg i := ⟨38+i.val,by omega⟩
  base := 45
  temp := 46
  inj := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  base_ne := by decide
  temp_ne := by decide
  sep := by decide

def dispatch (pc : ℕ) := pc+2*counter.length
def site (pc : ℕ) := dispatch pc+1

/-- At 47 we keep the success flag. A successful earlier guess skips
the trial and the flag copy. Both paths restart the carry loop. -/
def visits (worker : Segment 48) : Segment 48 where
  size := 2*counter.length + 1 + (trial worker).size + 3
  code pc :=
    let p := site pc
    Link.compile layout pc (p+(trial worker).size+3) counter ++
      [.branch (.eq 47 39) (p+(trial worker).size+1)] ++
      (trial worker).code p ++
      [.op (.copy 47 31),.op (.copy 42 41),.jump (loc pc 1)]
  length pc := by simp only [List.length_append,List.length_cons,List.length_nil,
    Link.length,Segment.length]

variable {V : Type} {d : Indexed.Data V}
  {q i pc g j n h : ℕ} {Q : Program .standard 48} {worker : Segment 48}
  {key : V → ℕ} {A M N : Mem} {x y z : Data 48} {s t : State 7}

theorem good (h : worker.Good) : (visits worker).Good := by
  intro pc
  have c (r : ℕ) : Link.Fixed (Link.compile layout pc r counter) :=
    ⟨Link.randFree _ _ _ fixed.2.1,Link.noWidth _ _ _ fixed.2.2⟩
  have br (p : ℕ) : Link.Fixed (r:=48) [.branch (.eq 47 39) p] := by
    simp [Link.Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth]
  refine (((c _).append (br _)).append (LinkTrial.good h _)).append ?_
  simp [Link.Fixed,Program.IsRandFree,Instr.IsRandFree,Program.ReadsWidth,Instr.ReadsWidth,Op.ReadsWidth]

structure Block (Q : Program .standard 48) (pc : ℕ) (worker : Segment 48) : Prop where
  linked : Link.Linked layout pc (site pc+(trial worker).size+3) counter Q
  skip : Q[dispatch pc]? = some (.branch (.eq 47 39) (site pc+(trial worker).size+1))
  call : At Q (site pc) ((trial worker).code (site pc))
  back : At Q (site pc+(trial worker).size)
    [.op (.copy 47 31),.op (.copy 42 41),.jump (loc pc 1)]

theorem block (h : At Q pc ((visits worker).code pc)) : Block Q pc worker := by
  have a := h.left.left.right
  have b := h.left.right
  have c := h.right
  simp only [List.length_append,List.length_cons,List.length_nil,Link.length,
    Segment.length,← Nat.add_assoc] at a b c
  exact ⟨h.left.left.left.linked,a.single,b,c⟩

structure Live (q i g j : ℕ) (d : Indexed.Data V) (key : V → ℕ)
    (s : State 7) (x : Data 48) (A : Mem) (h : ℕ) : Prop where
  header : Header x d q i g j
  mem : x.mem = pair (width q) s.data.mem A
  saved : x.regs 47 = h
  words : Words (width q) A
  small : s.data.Bounded (width q)
  graph : WorkTransfer.Source q i s.data.mem key d
  view : View layout (width q) 0 s.data x

theorem Live.rebuild (k : Header x d q i g j) (mem : x.mem = pair (width q) s.data.mem A)
    (b : x.regs 47 = h) (ha : Words (width q) A) (hs : s.data.Bounded (width q))
    (hg : WorkTransfer.Source q i s.data.mem key d)
    (hr : ∀ r, x.regs (layout.reg r) = s.data.regs r) (zero : x.regs 45 = 0) :
    Live q i g j d key s x A h :=
  ⟨k,mem,b,ha,hs,hg,hr,zero,fun a f => by rw [Nat.zero_add,mem,WorkMemory.low f]⟩

end DFVS.Flat.LinkCarry
