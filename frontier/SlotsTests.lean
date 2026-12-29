import Schedule

/-!
A regression test of the data transfers in Slots.archive and Slots.siblings.
The host supplies the call sequence, pivot, round masks and indexed replies.
Each Word-RAM invocation runs the fixed program on the preceding invocation's
memory. A separate reference image checks every cell after every invocation.
This is a test of data movement, not an implementation of the indexed calls.
-/
namespace DFVS.Flat.Slots.Tests
open Cslib.WordRAM

private abbrev Image := Array ℕ
private abbrev Graph := Indexed.Data ℕ
private abbrev Keys := List ℕ
private abbrev Answer := Option Keys

private def q := 24
private def w := width q
private def graphBase := 8*q
private def outer := stride q
private def caller := 2*stride q
private def cells := 4*stride q+17

-- Distinct, non-Boolean words in dirty slots and in the trailing guard.
private def dirty : Image := (Array.range cells).map (fun z => 73+z)
private def readMem (m : Image) : Induce.Mem := fun z => m[z]?.getD 0

private def writeList (m : Image) (base : ℕ) (xs : List ℕ) : Image :=
  xs.zipIdx.foldl (fun a x => a.set! (base+x.2) x.1) m

private def words (g : Graph) :=
  g.vs.flatMap (fun a => [a,a]) ++ g.es.flatMap (fun (a,b) => [a,b])

private def restrict (g : Graph) (mask : Keys) : Graph :=
  ⟨g.vs.filter mask.contains, g.es.filter fun (u,v) => mask.contains u && mask.contains v⟩

private def writeMask (m : Image) (s : ℕ) (vs mask : Keys) :=
  vs.foldl (fun a v => a.set! (s+v) (mask.contains v).toNat) m

private def writeBank (m : Image) (s t : ℕ) (vs : Keys) :=
  vs.foldl (fun a v => a.set! (t+v) m[s+v]!) m

private def checkList (tag : String) (m : Image) (base : ℕ) (xs : List ℕ) : IO Unit := do
  unless (m.extract base (base+xs.length)).toList == xs do
    throw (IO.userError s!"{tag} wrong record list at address {base}")

private def checkMask (tag : String) (m : Image) (base : ℕ) (vs mask : Keys) : IO Unit := do
  for v in vs do
    unless m[base+v]! == (mask.contains v).toNat do
      throw (IO.userError s!"{tag} wrong mask bit at address {base+v}")

private def checkFrame (tag : String) (m n : Image) (lo hi : ℕ) : IO Unit := do
  unless m.extract lo hi == n.extract lo hi do
    throw (IO.userError s!"{tag} clobbered [{lo},{hi})")

/-- Only the words read back from actual memory are passed to the next
call. The test model stores a finite prefix containing all four regions. -/
private def capture (tag : String) (expected : Image) (mem : Induce.Mem) : IO Image := do
  let mut m := Array.emptyWithCapacity cells
  for i in [:cells] do
    let z := mem i
    unless z == expected[i]! && z < 2^w do
      throw (IO.userError s!"{tag} memory[{i}] is {z}, expected {expected[i]!}")
    m := m.push z
  return m

private def advance {r : ℕ} (tag : String) (code : Program .standard r)
    (x : State r) (n : ℕ) : IO (State r) := do
  let mut z := x
  for _ in [:n] do
    match step w code z with
    | .next y => z := y
    | .halt _ => throw (IO.userError s!"{tag} early halt at PC {z.pc}")
    | .fault => throw (IO.userError s!"{tag} fault at PC {z.pc}")
  return z

private def invoke {r : ℕ} (tag : String) (code : Program .standard r)
    (x : State r) (ticks output : ℕ) (expected : Image) : IO (Image × (Fin r → ℕ)) := do
  let z ← advance tag code x (ticks-1)
  match step w code z with
  | .halt v =>
    unless v == output && run w code ticks x == some (output,ticks) do
      throw (IO.userError s!"{tag} wrong halt or time at PC {z.pc}, expected ({output},{ticks})")
  | _ => throw (IO.userError s!"{tag} expected halt at {ticks}, got PC {z.pc}")
  return (← capture tag expected z.data.mem,z.data.regs)

private def move (m : Image) (i j len : ℕ) : IO Image := do
  let expect := writeList m j (m.extract i (i+len)).toList
  let (n,r) ← invoke "Copy" Copy.program ⟨0,(Copy.entry (readMem m) i j len).data⟩
    (6*len+2) (j+len) expect
  unless r 2 == i+len && r 4 == j+len do
    throw (IO.userError "Copy end cursors")
  return n

private def send (m : Image) (g : Graph) (i s t : ℕ) : IO Image := do
  checkList "Scatter source graph" m i (words g)
  let (n,r) ← invoke "Scatter" Scatter.program (Scatter.entry (readMem m) g i s t)
    (9*g.vs.length+2) 1 (writeBank m s t g.vs)
  unless r 1 == i+2*g.vs.length do throw (IO.userError "Scatter end cursor")
  return n

private structure Slice where
  lo : ℕ
  mid : ℕ
  stop : ℕ

private def Slice.size (x : Slice) := x.stop-x.lo
private def Slice.toSlot (x : Slice) (base : ℕ) : Slice :=
  ⟨base+x.lo,base+x.mid,base+x.stop⟩

private def checkSlice (tag : String) (m : Image) (x : Slice) (g : Graph) : IO Unit := do
  unless x.mid == x.lo+2*g.vs.length && x.stop == x.mid+2*g.es.length do
    throw (IO.userError s!"{tag} wrong boundaries {x.lo},{x.mid},{x.stop}")
  checkList tag m x.lo (words g)

/-- Induce returns the split and output limit in registers 7 and 5.
These are the entry coordinates for the next child and later copies. -/
private def induce (m : Image) (g : Graph) (out mark : ℕ) (keep : Keys) :
    IO (Image × Slice) := do
  let child := restrict g keep
  let expected := writeList m out (words child)
  let records := g.vs.map (fun a => (a,a)) ++ g.es
  let ticks := records.foldl (fun t (u,v) =>
    t + if !keep.contains u then 8 else if !keep.contains v then 11 else 16) 9
  let x := Induce.entry (readMem m) g graphBase out mark
  let (n,r) ← invoke "Induce" Induce.program ⟨0,x.data⟩ ticks
    (out+(words child).length) expected
  let slice : Slice := ⟨out,r 7,r 5⟩
  checkSlice "Induce" n slice child
  return (n,slice)

private structure Plan where
  pivot : Option ℕ
  a : Keys
  b : Keys
  sep : Keys

private def checkPlan (tag : String) (m : Image) (loc : ℕ) (g : Graph) (p : Plan) : IO Unit := do
  checkMask tag m loc g.vs p.a
  checkMask tag m (loc+q) g.vs p.b
  checkMask tag m (loc+2*q) g.vs p.sep
  checkList tag m (loc+graphBase) (words g)

/-- At PC 5 only the pivot flag and pivot key are supplied. The round
output, if needed, is a scripted indexed response written via Slots.plans. -/
private def split (m : Image) (g : Graph) (p : Plan) : IO Image := do
  checkList "Split input" m graphBase (words g)
  let k := 3
  let x := SplitStart.entry (readMem m) g q k
  let first := 5*g.vs.length+1
  let u ← advance "SplitStart" SplitStart.program ⟨0,x.data⟩ first
  unless u.pc == 5 do throw (IO.userError "Missing pivot exchange")
  let blank := writeMask m 0 g.vs []
  let _ ← capture "SplitStart before pivot" blank u.data.mem
  let v := p.pivot.getD 0
  let y := (u.data.set 8 p.pivot.isSome.toNat).set 9 v
  let remaining := if p.pivot.isSome then g.vs.filter (· != v) else []
  let initial := writeMask (writeMask blank q g.vs remaining) (2*q) g.vs p.pivot.toList
  let (n,_) ← invoke "SplitStart after pivot" SplitStart.program ⟨5,y⟩
    (SplitStart.ram g.vs.length k p.pivot-first) (SplitStart.status k p.pivot) initial
  if p.pivot.isNone then
    checkPlan "Empty masks" n 0 g p
    return n
  let plan : Indexed.Division ℕ := ⟨p.sep.contains,p.a.contains,p.b.contains,k⟩
  let expected := writeMask (writeMask (writeMask n 0 g.vs p.a) q g.vs p.b) (2*q) g.vs p.sep
  let out ← capture "Scripted rounds" expected (plans q (readMem n) id g plan)
  checkPlan "Split" out 0 g p
  return out

private def transfer (m : Image) (g : Graph) (src dst len : ℕ) : IO Image := do
  let a ← send m g (src+graphBase) src dst
  let b ← send a g (src+graphBase) (src+q) (dst+q)
  let c ← send b g (src+graphBase) (src+2*q) (dst+2*q)
  let out ← move c (src+graphBase) (dst+graphBase) len
  checkFrame "Transfer middle" m out (dst+3*q) (dst+8*q)
  return out

private def archiveCall (m : Image) (g : Graph) (p : Plan) (j : ℕ) :
    IO (Image × Slice × Slice) := do
  let a ← split m g p
  let (b,left) ← induce a g (graphBase+(words g).length) 0 p.a
  let (c,right) ← induce b g left.stop q p.b
  let saved ← transfer c g 0 j (right.stop-graphBase)
  checkPlan "Archived parent" saved j g p
  let l := left.toSlot j
  let r := right.toSlot j
  checkSlice "Archived left" saved l (restrict g p.a)
  checkSlice "Archived right" saved r (restrict g p.b)
  checkFrame "Older slots" m saved outer j
  return (saved,l,r)

private def scriptedReply (m : Image) (g : Graph) (answer : Answer) : IO Image := do
  let expected := match answer with
    | none => m
    | some mask => writeMask m (7*q) g.vs mask
  let reply : Option (Indexed.Mask ℕ) := answer.map fun keys => keys.contains
  capture "Scripted reply" expected (publish q (readMem m) id g reply)

private def spillReply (m : Image) (g : Graph) (x : Slice) (answer : Answer)
    (s t : ℕ) : IO Image := do
  if let some mask := answer then
    checkMask "Spill source" m s g.vs mask
    let n ← send m g x.lo s t
    checkMask "Spill destination" n t g.vs mask
    return n
  return m

private def finishCall (m : Image) (g : Graph) (p : Plan) (l r answer : Answer) :
    IO Image := do
  checkPlan "Restored parent" m 0 g p
  let x := Merge.entry (readMem m) g q graphBase l.isSome r.isSome
  match l,r with
  | some left,some right =>
    let a := restrict g p.a
    let b := restrict g p.b
    checkMask "Left reply" m (3*q) a.vs left
    checkMask "Right reply" m (4*q) b.vs right
    let u := left.filter p.a.contains
    let v := right.filter p.b.contains
    let union := p.sep ++ u ++ v
    let expected := writeMask (writeMask (writeMask m (5*q) g.vs u) (6*q) g.vs v)
      (7*q) g.vs union
    let ticks := g.vs.foldl (fun t key =>
      t+20+2*(p.a.contains key).toNat+2*(p.b.contains key).toNat) 4
    let (n,_) ← invoke "Merge" Merge.program ⟨0,x.data⟩ ticks 1 expected
    checkMask "Merged W" n (7*q) g.vs union
    scriptedReply n g answer
  | _,_ =>
    unless answer.isNone do throw (IO.userError "Inconsistent failure script")
    let (n,_) ← invoke "Merge reject" Merge.program ⟨0,x.data⟩ (if l.isNone then 2 else 3) 0 m
    return n

private inductive Script
  | reply (answer : Answer)
  | fork (plan : Plan) (left right : Script) (answer : Answer)

private def Script.result : Script → Answer
  | .reply a => a
  | .fork _ _ _ a => a

/-- Each recursive call reuses the active region. Copy the left reply
to the waiting frame, then run the right child with the very same
scratch space. The child's live keys are re-read from saved records. -/
private def play (m : Image) (g : Graph) (j : ℕ) : Script → IO Image
  | .reply answer => do
    checkList "Leaf input" m graphBase (words g)
    scriptedReply m g answer
  | .fork p l r answer => do
    let a := restrict g p.a
    let b := restrict g p.b
    let (saved,left,right) ← archiveCall m g p j
    let top := j+stride q
    let loadL ← move saved left.lo graphBase left.size
    let afterL ← play loadL a top l
    checkFrame "Left subtree crossed frame" saved afterL outer top
    let waiting ← spillReply afterL a left l.result (7*q) (j+3*q)
    checkPlan "Waiting parent" waiting j g p
    checkSlice "Waiting right" waiting right b
    let loadR ← move waiting right.lo graphBase right.size
    let afterR ← play loadR b top r
    checkFrame "Right subtree changed waiting reply or graph" waiting afterR outer top
    let withR ← spillReply afterR b right r.result (7*q) (4*q)
    let withBoth ← spillReply withR a left l.result (j+3*q) (3*q)
    checkPlan "Before parent reload" withBoth j g p
    checkSlice "Preserved left input" withBoth left a
    checkSlice "Preserved right input" withBoth right b
    let back ← transfer withBoth g j 0 (words g).length
    let result ← finishCall back g p l.result r.result answer
    checkFrame "Protected prefix" m result outer j
    return result

-- Non-monotone keys and interleaved cross arcs exercise both filters.
private def parent : Graph :=
  ⟨[9,23,13,8,21,17,2,4],
   [(4,23),(4,4),(9,21),(8,13),(17,8),(23,4),(13,9),(23,17),
    (21,9),(8,17),(13,13),(2,4),(21,2),(2,2)]⟩

private def rootPlan : Plan := ⟨some 13,[4,17,8,23],[9,21,2],[13]⟩

-- The scripted restored answers differ from W. The second subtree
-- overwrites the deeper saved region used by the first subtree.
private def nested : Script :=
  .fork rootPlan
    (.fork ⟨some 8,[4,23],[17],[8]⟩ (.reply (some [4])) (.reply (some [])) (some [4,17]))
    (.fork ⟨some 2,[9,21],[2],[]⟩ (.reply (some [21])) (.reply (some [2])) (some [9,2]))
    (some [4,8,13,21,2])

def runTests : IO Unit := do
  let start := writeList dirty graphBase (words parent)
  -- Keep a genuine older archive below both recursive saved regions.
  let (older,_,_) ← archiveCall start parent rootPlan outer
  let done ← play older parent caller nested
  checkMask "Root publication" done (7*q) parent.vs [4,8,13,21,2]
  checkFrame "Nested guard" older done (4*stride q) cells
  -- Reuse dirty masks after a successful pass. Neither failure carries
  -- an answer, even if a stale payload remains at the previous key.
  let leftFail ← play done parent caller
    (.fork rootPlan (.reply none) (.reply (some [9,2])) none)
  let rightFail ← play leftFail parent caller
    (.fork rootPlan (.reply (some [4,17])) (.reply none) none)
  -- Empty children test repeated output cursors and zero-length copies.
  let g : Graph := ⟨[21,8],[(8,21)]⟩
  let small := writeList rightFail graphBase (words g)
  let last ← play small g caller
    (.fork ⟨none,[],[],[]⟩ (.reply (some [])) (.reply (some [])) (some []))
  checkMask "Empty answer" last (7*q) g.vs []
  checkFrame "Older archive" older last outer caller
  checkFrame "Trailing guard" dirty last (4*stride q) cells
  IO.println "Slot transfers passed nested siblings, a protected outer archive, both failure paths and empty children with scripted indexed replies."

end DFVS.Flat.Slots.Tests

def main : IO Unit := DFVS.Flat.Slots.Tests.runTests
