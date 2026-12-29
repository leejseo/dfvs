import Raw

/-! Exercise the two memories together. Use the live controller registers
for the stack, child budgets and success bits. The indexed split rounds and
disjoint solver consume live masks. No answers are scripted.
RestorationTests exercises the individual restoration calls separately. -/
namespace DFVS.Flat.Raw.Tests
open Cslib.WordRAM
open Induce (Mem)
open Indexed (Mask oracleFree)
variable {V : Type}

private def steps {r : ℕ} (w : ℕ) (p : Program .standard r) (s : State r) (n : ℕ) :
    IO (State r) := do
  let mut z := s
  for _ in [:n] do
    let .next y := step w p z | throw (IO.userError s!"Expected step at {z.pc}")
    z := y
  return z

private def invoke {r : ℕ} (w : ℕ) (p : Program .standard r) (s : State r) (bound : ℕ) :
    IO (Mem × ℕ) := do
  let mut z := s
  for _ in [:bound] do
    match step w p z with
    | .next y => z := y
    | .halt v => return (z.data.mem,v)
    | .fault => throw (IO.userError s!"Word-RAM fault at {z.pc}")
  throw (IO.userError "Subroutine exceeded its allowance")

private def control (w : ℕ) (s : State 12) (ticks pc : ℕ) : IO (State 12) := do
  let z ← steps w InitControl.program s ticks
  unless z.pc == pc do throw (IO.userError s!"Expected controller PC {pc}, got {z.pc}")
  return z

private def copy (q : ℕ) (M : Mem) (i j n : ℕ) : IO Mem := do
  let (N,e) ← invoke (Slots.width q) Copy.program ⟨0,(Copy.entry M i j n).data⟩ (6*n+2)
  unless e == j+n do throw (IO.userError "Wrong copy endpoint")
  return N

private def send (q : ℕ) (M : Mem) (d : Indexed.Data V) (i s t : ℕ) : IO Mem := do
  let (N,1) ← invoke (Slots.width q) Scatter.program (Scatter.entry M d i s t)
    (9*d.vs.length+2) | throw (IO.userError "Scatter failed")
  return N

private def transfer (q : ℕ) (M : Mem) (d : Indexed.Data V) (i j n : ℕ) : IO Mem := do
  let mut N := M
  for k in [:3] do N ← send q N d (i+8*q) (i+k*q) (j+k*q)
  copy q N (i+8*q) (j+8*q) n

private def verify (M : Mem) (i : ℕ) (xs : List ℕ) : IO Unit := do
  for x in xs, z in [:xs.length] do
    unless M (i+z) == x do throw (IO.userError s!"Wrong record at {i+z}")

private def readMask (M : Mem) (key : V → ℕ) (base : ℕ) : Mask V :=
  fun v => M (base+key v) == 1

private def listKeys (q : ℕ) (d : Indexed.Data V) (M : Mem) (h out : ℕ) : IO (Mem × ℕ) := do
  let (N,e) ← invoke (Slots.width q) Reinsert.program
    ⟨0,(Reinsert.listEntry M d (8*q) h out).data⟩ (11*d.vs.length+3)
  return (N,e-out)

private def compress [Fintype V] [DecidableEq V] (q : ℕ) (key : V → ℕ)
    (d : Indexed.Data V) (M : Mem) (h j : ℕ) : IO (Mem × Bool) := do
  let w := Slots.width q
  let (P,s) ← listKeys q d M h (4*q)
  let mut z := SubsetLoop.entry P (4*q) s
  let mut saved : Option (Mask V) := none
  for _ in [:15*2^s-12] do
    if z.pc == 0 && saved.isNone then
      let A := z.data.mem
      let I := readMask A key 0
      let start : State 15 := ⟨0,(GuessGuard.entry A d q h j).data⟩
      let some (flag,ticks) := run w GuessGuard.program (GuessGuard.ram d) start |
        throw (IO.userError "Guard did not halt")
      let done ← steps w GuessGuard.program start (ticks-1)
      let B := done.data.mem
      saved := (GuessGuard.resume d I (readMask B key (5*q)) j (done.data.regs 8) flag).val
      z := {z with data := {z.data with mem := B}}
    match step w SubsetLoop.program z with
    | .next y => z := y
    | .halt 1 =>
      if let some X := saved then return (Slots.put z.data.mem h q key d X,true)
      return (z.data.mem,false)
    | _ => throw (IO.userError "Counter fault or wrong flag")
  throw (IO.userError "Unfinished subset counter")

private def restore [Fintype V] [DecidableEq V] (q : ℕ) (key : V → ℕ)
    (d : Indexed.Data V) (M : Mem) (k : ℕ) : IO (Mem × Bool) := do
  let w := Slots.width q
  let (A,_) ← invoke w Restoration.clearProgram ⟨0,Restoration.cleared M q d⟩ (5*d.vs.length+2)
  let (B,r) ← listKeys q d A (7*q) (10*q)
  let base := Restoration.base q
  let stride := Isolate.stride q
  let mut P := B
  if r > 0 then
    let len := 2*d.es.length
    let T ← copy q B (8*q+2*d.vs.length) (base+1) len
    let (U,_) ← invoke w Restoration.header ⟨0,Restoration.headData T base (base+1+len)⟩ 2
    P := U
  let L := d.vs.filter (readMask M key (7*q))
  unless L.length == r do throw (IO.userError "Wrong list length")
  let (T,_) ← invoke w Isolate.program ⟨0,(Isolate.entry P (10*q) r base stride).data⟩
    (Isolate.cost d L)
  P := T
  let F := (Isolate.frames d L).zipIdx.reverse
  for j in [:k+1] do
    let mut h := 0
    let mut ok := true
    for ((g,v),i) in F do
      let addr := base+i*stride
      verify P addr (Isolate.slot key g addr)
      unless P (10*q+i) == key v do throw (IO.userError "Wrong archived key")
      let out := Restoration.other q h
      let (Z,flag) ← invoke w Reinsert.program
        ⟨0,(Reinsert.insertEntry P g (8*q) h out j (P (10*q+i))).data⟩ (14*g.vs.length+4)
      h := out
      P := Z
      if flag == 0 then
        let (R,success) ← compress q key g Z h j
        P := R
        if !success then
          ok := false
          break
    if ok then return (← send q P d (8*q) h (7*q),true)
  return (P,false)

private def recurse (q w : ℕ) : (fuel : ℕ) → {V : Type} → [Fintype V] → [DecidableEq V] →
    (V → ℕ) → Indexed.Data V → ℕ → State 12 → Mem → IO (State 12 × Mem)
  | 0, _, _, _, _, _, _, s, M => do return (← control w s 3 37,M)
  | fuel+1, _, _, _, key, d, j, s, M => do
    let records := Induce.pack key d
    verify M (8*q) records
    let k := s.data.regs 3
    unless s.data.regs 4 == fuel+1 && s.data.regs 5 == d.vs.isEmpty.toNat do
      throw (IO.userError "Wrong child fuel or empty bit")
    if d.vs.isEmpty then return (← control w s 4 37,M)
    let s ← control w s 2 14
    let W := Slots.width q
    let ticks := 5*d.vs.length+1
    let x ← steps W SplitStart.program ⟨0,(SplitStart.entry M d q k).data⟩ ticks
    let pivot := (d.pivot (readMask x.data.mem key 0)).val
    let request := (x.data.set 8 pivot.isSome.toNat).set 9 ((pivot.map key).getD 0)
    let (P,flag) ← invoke W SplitStart.program ⟨5,request⟩ (SplitStart.ram d.vs.length k pivot-ticks)
    if flag == 0 then return (← control w ⟨14,s.data.set 7 0⟩ 4 37,P)
    let plan := match pivot with
      | none => (⟨Indexed.zero,Indexed.zero,Indexed.zero,k⟩ : Indexed.Division _)
      | some v => (d.rounds v k flag (readMask P key (2*q)) (readMask P key q)).val
    let P := if pivot.isSome then Slots.plans q P key d plan else P
    let a := (d.induce plan.A).val
    let b := (d.induce plan.B).val
    let la := 8*q+records.length
    let (P,lb) ← invoke W Induce.program ⟨0,(Induce.entry P d (8*q) la 0).data⟩ (16*d.vol)
    let (P,endPos) ← invoke W Induce.program ⟨0,(Induce.entry P d (8*q) lb q).data⟩ (16*d.vol)
    let P ← transfer q P d 0 j (endPos-8*q)
    let registers := (((s.data.set 7 1).set 8 (decide (la = lb)).toNat).set 9
      (decide (lb = endPos)).toNat).set 11 plan.budget
    let s ← control w ⟨14,registers⟩ 19 12
    let P ← copy q P (j+la) (8*q) (lb-la)
    let (s,P) ← recurse q w fuel (fun u => key u.val) a (j+14*q) s P
    let left := s.data.regs 6 == 1
    let P ← if left then send q P a (j+la) (7*q) (j+3*q) else pure P
    let s ← control w s 16 12
    let P ← copy q P (j+lb) (8*q) (endPos-lb)
    let (s,P) ← recurse q w fuel (fun u => key u.val) b (j+14*q) s P
    let right := s.data.regs 6 == 1
    let P ← if right then send q P b (j+lb) (7*q) (4*q) else pure P
    let s ← control w s 11 57
    unless s.data.regs 8 == left.toNat && s.data.regs 6 == right.toNat && s.data.regs 3 == k do
      throw (IO.userError "Wrong values on return to parent")
    let P ← if left then send q P a (j+la) (j+3*q) (3*q) else pure P
    let P ← transfer q P d j 0 records.length
    verify P (8*q) records
    let (P,status) ← invoke W Merge.program
      ⟨0,(Merge.entry P d q (8*q) (s.data.regs 8 == 1) (s.data.regs 6 == 1)).data⟩
      (24*d.vs.length+4)
    let (P,success) ← if status == 0 then pure (P,false) else restore q key d P (s.data.regs 3)
    return (← control w ⟨57,s.data.set 6 success.toNat⟩ 1 37,P)

private def check {n : ℕ} (es : List (Fin n × Fin n)) (k : ℕ) (opt : ℕ) : IO Unit := do
  let m := es.length
  let q := n+m+1
  let (A,l) ← invoke (Slots.width q) Dedup.program (State.init (Dedup.input es k)) (64*q)
  let mut arcs : List (Fin n × Fin n) := []
  for i in [:l] do
    let u := A (4+2*m+2*i)
    let v := A (4+2*m+2*i+1)
    if hu : u < n then
      if hv : v < n then
        arcs := (⟨u,hu⟩,⟨v,hv⟩)::arcs
      else throw (IO.userError "Invalid head")
    else throw (IO.userError "Invalid tail")
  let xs := arcs.reverse
  let B ← copy q A (4+2*m) (8*q+2*n) (2*l)
  let (M,_) ← invoke (Slots.width q) PackRoot.program (diagonal q n B) (7*n+2)
  let w := InitControl.width n l
  let s ← control w (State.init [A 1,l,A 3]) (InitControl.count n) 12
  let (s,N) ← recurse q w (s.data.regs 4) Fin.val (InitControl.graph xs) (14*q) s M
  let s ← control w s 1 58
  let .halt flag := step w InitControl.program s | throw (IO.userError "Missing root halt")
  let result := Slots.answer n m N flag
  let view := fun a : Option (Mask (Fin n)) => a.map fun f => (List.finRange n).filter f
  if hx : xs.Nodup then
    let expected := (InitControl.task hx k).search.val
    unless view result == view expected && result.isSome == decide (opt ≤ k) &&
        ((view result).map List.length).getD opt == opt do
      throw (IO.userError s!"Input {es}, k={k}: got {view result}, expected {view expected}")
  else throw (IO.userError "Duplicate survived the input scan")

def runTests : IO Unit := do
  check (n := 0) [] 0 0
  check (n := 1) [] 0 0
  check (n := 1) [(0,0)] 0 1
  check (n := 1) (List.replicate 12 (0,0)) 2 1
  check (n := 2) [(1,0),(1,0)] 1 0
  check (n := 2) [(0,1),(1,0),(0,1)] 1 1
  check (n := 2) [(0,0),(1,1)] 1 2
  check (n := 3) [(0,1),(1,2),(2,0)] 1 1
  let pairs : List (Fin 2 × Fin 2) := [(0,0),(0,1),(1,0),(1,1)]
  for bits in [:16] do
    let es := pairs.filter fun e => bits.testBit (2*e.1.val+e.2.val)
    let loops := (bits.testBit 0).toNat + (bits.testBit 3).toNat
    let cycle := (bits.testBit 1 && bits.testBit 2).toNat
    for k in [:3] do check es k (max loops cycle)
  IO.println "Recursive controller and data memory agreed with indexed search on 56 raw inputs."

end DFVS.Flat.Raw.Tests

def main : IO Unit := DFVS.Flat.Raw.Tests.runTests
