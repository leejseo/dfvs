# Directed feedback sets in Lean 4

[Manuscript (PDF)](output/pdf/DFVS.pdf) · [Fixed Word-RAM theorem](frontier/EndPoint.lean) · [Indexed solver](DFVS/RamPacked.lean) · [Recursive memory proof](frontier/Raw.lean) · [Binomial search](frontier/Solve.lean) · [Verifier](frontier/Frontier.lean) · [Lean statements](DFVS/Main.lean) · [Declaration index](paper/DECLARATIONS.md) · [Word-RAM verification](frontier/verification.txt) · [Library verification](verification.txt)

We used OpenAI's GPT-Astra 6.3 to formalize our preprint [*A Nearly Single-Exponential Algorithm for Directed Feedback Vertex Set*](https://hexagonmath.org/2612.01896) in Lean 4. We also formalized the reduction to directed feedback arc set. The [manuscript](output/pdf/DFVS.pdf) follows the Lean proofs. In its right margin, click a file name or line range under **Statement**, **Proof** or **Definition** to open that part of the Lean source on GitHub.

## Independent work

Daniel Lokshtanov, M. S. Ramanujan and Saket Saurabh independently obtained a $2^{O(k(1+\log^{\ast} k))}(n+m)$-time algorithm for Directed Feedback Vertex Set in [*When Recursion is Better than Permutation: Breaking the Factorial Barrier for Directed Feedback Vertex Set*](https://arxiv.org/abs/2612.23251) (arXiv:2612.23251).

## A fixed Word-RAM program for vertex deletion

[EndPoint.dfvs](frontier/EndPoint.lean#L35-L41) bounds the first halting time and proves correctness of one deterministic program in CSLib Frontier's standard Word-RAM model. The program has [100,531 instructions](frontier/EndWidth.lean#L37-L51) and 345 registers. It uses a single memory, reads no word-width parameter and makes no external calls. The Lean theorem takes only the graph size, the arc list and the budget.

Let $m$ count all occurrences in the input list, $q=n+m+1$, and $L(k)$ denote the iterated binary logarithm. For word width $w$, the time $t$ through the first halt satisfies

$$
\begin{aligned}
 w &= \max\{2\lfloor\log_2 q\rfloor+12,\ 8\min(k,n)+13\},\\
 t &\le 2^{kL(k)+303(k+1)}q.
\end{aligned}
$$

For $n+m>0$, [EndPoint.nonempty](frontier/EndWidth.lean) gives $t\le 2^{kL(k)+304(k+1)}(n+m)$. A larger width preserves the same execution. The width can grow linearly in the parameter. We count unit-cost Word-RAM instructions, including the final halt. The bound excludes placing the input in the initial state and reading the result after the halt. It gives no runtime guarantee for Lean's evaluator.

The [input and output specification](frontier/EndSpec.lean#L170-L185) uses vertices numbered from zero. The initial list is $n,m,\min(k,n)$ followed by both endpoints of each arc in order. The machine stores its length at address zero and the list starting at one. Loops, repeated arcs, isolated vertices and the empty graph are allowed.

* At the halt at instruction 8910, register 337 is zero exactly when every feedback vertex set has more than $k$ vertices.
* Otherwise register 337 is one. The $n$ cells starting at $7q$ are bits. Vertex $v$ belongs to the answer exactly when cell $7q+v$ contains one. The answer has minimum size among all feedback vertex sets.

The [assembly proof](frontier/EndAssembly.lean) connects [recursive control](frontier/RecSolve.lean), [vertex restoration](frontier/BackSolve.lean), [ticket enumeration](frontier/TicketBack.lean) and [the traversal of each ticket](frontier/WalkSweep.lean). The [graph operations](frontier/WalkISAJobs.lean) include the flow searches, residual graph computations and separator choices. The [proposal test](frontier/WalkWorker.lean) uses the graph memory left by the traversal. Theorem 23.263 on [page 226](output/pdf/DFVS.pdf#page=226) gives the full result. The arc-deletion bound uses the graph-scan model.

## Indexed solver for vertex deletion

[`DFVS.Indexed.WordRAM.solve`](DFVS/RamDriver.lean#L82-L93) takes a vertex count, an unsorted list of ordered pairs and a budget. It returns an optional mask and the number of transitions up to the first halt. The mask marks a **minimum** feedback vertex set. The result is `none` exactly when no such set has size at most the budget. Loops, repeated pairs, isolated vertices and the empty graph are allowed.

For example, the following Lean code runs the machine on one vertex with two copies of a loop.

```lean
import DFVS
open DFVS.Indexed

def exampleRun (n : Nat) (es : List (Fin n × Fin n)) (k : Nat) :=
  let (ans,steps) := WordRAM.solve n es k
  (ans.map (fun x => (List.finRange n).filter x), steps)

#eval exampleRun 1 [(0,0),(0,0)] 0  -- (none, 136)
#eval exampleRun 1 [(0,0),(0,0)] 1  -- (some [0], 764)
```

Let $m$ be the length of the input list, counting repetitions. Write $L(k)$ for the iterated binary logarithm with $L(0)=L(1)=0$. [`WordRAM.physical`](DFVS/RamPhysical.lean#L96-L122) proves correctness, absence of stack overflow and a bound on the first halting time $t$ for arbitrary initial scratch and return banks. With $w$ bits per word the bounds are

$$
\begin{aligned}
 t &\le 2^{kL(k)+264(k+1)}(n+m+1), \\
 w &\le kL(k)+282(k+1)+3\lfloor\log_2(n+m+1)\rfloor .
\end{aligned}
$$

For $n+m>0$ this gives $t\le 2^{kL(k)+265(k+1)}(n+m)$. The [driver](DFVS/RamDriver.lean#L14-L55) stops on the first terminal state. It does not precompute $t$. The count starts at [`boot`](DFVS/RamWord.lean) with the machine width selected. The example converts the returned mask to a list for display after the machine stops.

Sections 12–18 of the [manuscript](output/pdf/DFVS.pdf) follow this implementation.

| Operation | Lean source |
| --- | --- |
| Read the pairs and remove duplicates | [Load](DFVS/RamLoad.lean), [direct-address input](DFVS/RamAddressLoad.lean) |
| Construct the network, find paths and update residual flow | [Network](DFVS/RamNet.lean), [flow](DFVS/RamFlow.lean), [bounds on words](DFVS/RamFlowWords.lean) |
| Label strong components, select cuts and split the graph | [Components](DFVS/RamScc.lean), [median](DFVS/RamMedian.lean), [split](DFVS/RamDivide.lean) |
| Generate and check branches | [Tickets](DFVS/RamTicketProgram.lean), [cut paths](DFVS/RamSides.lean), [disjoint compression](DFVS/RamDisjoint.lean) |
| Build induced graphs, restore vertices and solve recursively | [Restriction](DFVS/RamInduce.lean), [restoration](DFVS/RamRestore.lean), [search](DFVS/RamSolveValid.lean), [full solver](DFVS/RamEnd.lean) |
| Address tables, save return labels and deliver the mask | [Offsets](DFVS/RamAddress.lean), [registers](DFVS/RamRegisters.lean), [stack](DFVS/RamStack.lean), [output](DFVS/RamPhysical.lean) |

### What a transition counts

The [indexed machine](DFVS/RamProgram.lean) counts a call, a return or one ordinary step as one transition. Tables support indexed reads and writes. For example, `Function.update` models a single write. The finite stack pointer and serial number are words. The machine uses typed return labels with saved locals. The [address layout](DFVS/RamArena.lean) and local arithmetic bounds are proved separately.

The program type allows Lean functions as step bodies and continuations. It does not check that an arbitrary body consists of a bounded number of elementary word operations, or compile every saved local to a flat word array. The theorem counts this program's indexed transitions. Evaluating chains of functional updates in Lean or in generated C can cost more. The proof gives no native runtime or fixed 64-bit guarantee.

## Array solver and certificates

[`DFVS.Indexed.Packed.solve`](DFVS/RamPacked.lean#L115-L129) has the same input as `WordRAM.solve`. On success it returns a vector of $n$ integers and the elapsed time. The zeros mark deleted vertices. The positive labels strictly decrease along every arc between surviving vertices, so no directed cycle survives. The solver can break ties differently because its input routine changes the order of the arcs.

For an arbitrary budget, [`Packed.capped`](DFVS/RamPacked.lean#L187-L205) replaces $k$ by $\min(k,n)$ before choosing the width. Every vertex set has at most $n$ elements, so this preserves the specification and can only decrease the time bound. [`Packed.capped_clock`](DFVS/RamPacked.lean#L210-L226) proves that the short-word counter recovers the first halting time and that its array cursor fits in $2(1+\lfloor\log_2(n+m+1)\rfloor)+9$ bits.

[`Packed.first_halt`](DFVS/RamPacked.lean#L133-L150) proves the minimum-size and failure guarantees with the same indexed transition bound as above. Sections 19 and 20 give the following additional bounds.

* The [bucket loader](DFVS/RamBuckets.lean) prepends each target to a list for its source. A second pass remembers the last source that emitted each target. It takes exactly $8n+2m+11$ indexed transitions and uses at most $3n+3m$ data records, including the original list. This is a bound for loading the graph.
* The [return stack](DFVS/RamArrayStack.lean) stores live frames in a Lean `Array`. With $c$ calls there are exactly $c$ pushes, $c$ last-entry reads and $c$ pops. The proof also gives the exact maximum depth. It counts operations on the array, excluding runtime allocation and copying.
* The [certificate builder](DFVS/RamCertificate.lean) computes component ranks after deleting the proposed set. Each entry fits in the interval $[0,2n+2]$.
* The [short-word adder](DFVS/RamLimb.lean) represents one wide scalar by $285(k+1)^2$ words of $1+\lfloor\log_2(n+m+1)\rfloor$ bits. It reproduces the serial counter of the indexed machine from arbitrary scratch contents. This result covers scalar addition and the counter. The address width of the search still depends on the parameter.

## Fixed Word-RAM programs

Sections 21–24 use [CSLib Frontier's Word-RAM model](https://github.com/cslib-community/cslib-frontier/blob/v4.37.0/CslibFrontier/Computability/WordRAM/Defs.lean) and its [verified contiguous arrays](https://github.com/cslib-community/cslib-frontier/blob/v4.37.0/CslibFrontier/Computability/WordRAM/ListArray.lean). We use the standard instruction set. Section 22 and the first part of Section 23 use intermediate charges for indexed subroutines. The last theorem of Section 23 counts every executed instruction.

### Certificate and stack operations

The [verifier](frontier/Frontier.lean) has eight registers and 24 instructions. Its input begins with the address of the last certificate entry and the budget clipped to $n$, followed by the certificate and the original arcs. Each endpoint is encoded as the address of its label. Given entries in $[0,2n+2]$, the program checks the number of zeros and the two endpoint labels of each arc in at most

$$
7n+10m+8 \quad\text{instructions with}\quad \lfloor\log_2(n+m+1)\rfloor+2 \quad\text{bits per word}.
$$

The count includes the halt and starts with the encoded input in memory. [`Flat.feasible_iff`](frontier/Frontier.lean#L431-L450) proves that a set of vertices is feasible within budget exactly when it is the zero set of some accepted certificate. [`Flat.solver`](frontier/Frontier.lean#L453-L474) proves that a successful run of `Packed.solve` supplies an accepted certificate with the fewest zeros, and that failure excludes every accepted certificate. [`Flat.capped_solver`](frontier/Frontier.lean#L477-L487) gives the same guarantees for the clipped budget. Checking one certificate establishes feasibility. Optimality follows from the search proof.

The [stack operations](frontier/Stack.lean) use three registers and store one caller-supplied word per frame. Initializing the pointer from the input length and performing all pushes and pops takes $3+4c$ instructions. [`Flat.Stack.packed`](frontier/Stack.lean#L321-L340) proves that the input array remains intact and that the live labels occupy the cells immediately after it, for every prefix of the solver's stack operations. Producing a label, encoding the saved locals and transferring control on return are outside this count.

### Recursive calls in the indexed algorithm

Section 22 replaces the functions saved on a recursive return by two kinds of frames. A frame holds either the pending right graph or the completed left answer. [The first-order controller](DFVS/RamRecBase.lean) makes the same calls and returns the same mask, including ties. [The proof](DFVS/RamRec.lean#L92-L106) recovers the exact original indexed work and bounds the live records at every event.

For the following programs let the root have $n$ vertices, $m$ distinct arcs and clipped budget $b=\min(k,n)$. Write $Q=n+m+1$. Each program can use $\lfloor\log_2 Q\rfloor+5$ bits per word.

| Operation | Standard instructions | What the program receives |
| --- | --- | --- |
| [Initialize](frontier/InitControl.lean) and [dispatch recursive calls](frontier/Control.lean) | 12 instructions followed by a 47-instruction controller. Each live frame uses six words. | A header, space for the stack and the original arc endpoints. The indexed routines supply the results of the split and join. |
| [Construct a child](frontier/Induce.lean) | A 22-instruction program takes at most $16(v+e+1)$ steps for a parent with $v$ vertices and $e$ arcs. | The parent records and one mask. The [inherited keys](frontier/Keys.lean) preserve the parent numbering. |
| [Combine the child answers](frontier/Merge.lean) | A 28-instruction program takes at most $24v+4$ steps on success and three on failure. | Child success bits and, on success, the two answers, the separator, the two regions and the parent records. |

[The local memory layout](frontier/Store.lean) places eight mask arrays before the parent and its two children. [The bound over all calls](frontier/Ports.lean) counts the controller, the two restrictions at each successful split and the preparation of the restoration mask, including the halts. With indexed costs for computing each split and restoring a solution, the sum is at most

$$16\cdot 2^{bL(b)+263(b+1)}Q.$$

The Section 22 bound assumes these layouts at each call. Section 23 also counts the work of moving graphs and masks between calls.

### Data memory throughout the recursive search

[`Flat.Raw.solver`](frontier/Raw.lean) applies to any list of ordered pairs on $n$ vertices, including loops and repetitions. Here $m$ counts all occurrences and $Q=n+m+1$. The input is the three words $n,m,\min(k,n)$ followed by the endpoint pairs. The controller and data computations have the same sequence of recursive events. When the controller returns one, the bits at addresses $7Q+u$ identify a minimum feedback vertex set within budget. A zero return excludes any such set. The proof also identifies the particular answer chosen by the indexed recursion on the graph after removing repetitions.

| Operation | What the proof counts |
| --- | --- |
| [Remove repeated arcs](frontier/Dedup.lean) and [pack the records](frontier/Raw.lean) | A 30-instruction program takes $10m+7\ell+14$ steps for $\ell$ distinct pairs. Copying them and writing the vertex pairs takes another $12\ell+7n+4$. The mark table uses the initial zeros beyond the input. |
| [Find the pivot](frontier/Pivot.lean) | The two depth-first searches and the [arc scan](frontier/PivotScan.lean) find the first arc internal to a strong component, in input order. The programs take at most $109v+75e+13$ instructions for $v$ vertices and $e$ arcs in the current graph. |
| [Compute the root pair](frontier/RootQuery.lean) | [Build the network](frontier/NetBuild.lean) and run the [capped flow search](frontier/FlowStep.lean). On success the [reverse search](frontier/NetFlow.lean) reuses the final flow. The [residual numbering](frontier/Residual.lean) and [median calculation](frontier/NetMedian.lean) read the same arrays. The allowance is at most 30 times the indexed query time. |
| [Run the split rounds](frontier/QueryRounds.lean) | Each successful root query gives two masks. The [boundary and mask scans](frontier/RegionBanks.lean) take $204v+30e+48$ instructions. The [four cycle tests](frontier/Regions.lean) use the same memory, restoring the graph after each test. The split charge is at most 40 times the indexed split time. |
| [Initialize the split](frontier/SplitStart.lean), [save the parent](frontier/Archive.lean) and [visit both children](frontier/Visit.lean) | Copying $L$ consecutive words costs $6L+2$ instructions. Moving a mask at $v$ live vertex keys costs $9v+2$. The left reply survives the right call. Earlier suspended parents retain their graphs and masks. |
| [Restore a solution](frontier/Restoration.lean) | One scan lists the marked vertices. One descent [saves the graphs](frontier/Isolate.lean) for all trial budgets. The [reverse scans](frontier/Reinsert.lean) alternate between two answer banks. |
| [Enumerate intersections](frontier/SubsetLoop.lean) and [test each guess](frontier/GuessGuard.lean) | The counter uses seven registers and exactly $15\cdot 2^s-12$ instructions for $s$ keys, including the halt. Each test takes at most $14v+5$ instructions. The [first-success flag](frontier/Accumulator.lean) takes three instructions per tested visit and two per skipped visit. |
| [Pass a disjoint query](frontier/LinkTransfer.lean) | A single 117-instruction program copies the vertex records, filters the arcs and transfers the forbidden set. For $e'$ surviving arcs it takes $42v+24e+8e'+59$ instructions, including argument setup between the three scans. |
| [Enumerate tickets](frontier/TicketMachine.lean) | A 555-instruction program on 97 registers starts with the two parameters, reads both fields, [computes the digit maxima](frontier/ProfileMachine.lean) and runs both counters. The [charge including visits](frontier/TicketTotal.lean) is at most 33 times the indexed disjoint time. |
| [Select terminals](frontier/LinkAnswer.lean) | For resident masks and the scalar parameters, a single 92-register program runs the [witness search](frontier/LinkWitness.lean) and the selector within 1290 times the indexed selection time. |
| [Run a ticket](frontier/WalkRun.lean) | At each split, [choose nested subsets](frontier/ThinNest.lean), intersect with the active set and [select terminals](frontier/GateResult.lean). The [color table](frontier/ShadeColor.lean) survives every child. Each [cut](frontier/PoolResident.lean) updates the deletion and active banks at $20Q$ and $21Q$. A final copy takes the deletion mask to the verifier. |
| [Check a proposal](frontier/CheckSet.lean) and [return the first success](frontier/GuessWork.lean) | Count and test disjointness, isolate the proposed set, test for a cycle and restore the arcs. A successful guess leaves the answer at $5Q$. The remaining visits preserve it. |
| [Try budgets](frontier/Budgets.lean) and [visit the saved graphs](frontier/Ascent.lean) | Each failed traversal ends at the first failed insertion. A retry begins in that same memory. [Copying a successful answer](frontier/Scatter.lean) takes $9v+2$ instructions. The restoration charge is at most 48 times the indexed restoration time. |

The lower graph memory uses $w=2\lfloor\log_2 Q\rfloor+8$ bits per word and has at most $256Q^2$ addresses. The [two-bank layout](frontier/WorkMemory.lean) addresses the restoration and search memories with $w+1$ bits. The separate counter memory uses $4(h+p+1)+2$ bits for $h$ forbidden vertices and local budget $p$. The [recursive bound](frontier/Schedule.lean) pays for transfers at each node using the cost of the two indexed restrictions. Including input preparation and controller instructions, the **mixed charge** is at most

$$2^{kL(k)+270(k+1)}Q.$$

For a padded input with distinct pairs, [`Flat.Slots.joint`](frontier/Joint.lean) starts with the [57-instruction packing program](frontier/PackRoot.lean). Both theorems use a separate controller memory.

The [linker](frontier/LinkRun.lean) translates each worker instruction to two standard instructions and protects the caller's other memory and registers. The [calling convention](frontier/LinkCall.lean) counts argument assignments, the entry jump and return. The disjoint transfer uses these results.

The [raw split program](frontier/LinkRawSplit.lean) has 8,162 instructions and 48 registers. From raw input it runs all split rounds, including the residual searches and median cuts. For $k'=\min(k,n)$ it takes at most $(280000(k'+1)^2+600)Q$ steps. On nonempty input the halt bit reports the existence of a division.

The [compression loop](frontier/LinkEnumeration.lean) lists the keys, enumerates all intersections and preserves the first answer. It uses 505 instructions plus a single site for disjoint search. Its [trial code](frontier/LinkService.lean) passes the actual residual graph and budget to that site and handles the reply.

The mixed charge gives an intermediate bound. The [assembly](frontier/RecAttach.lean) includes register transfers, jumps and the cost of locating each ticket digit. The [final theorem](frontier/EndPoint.lean) counts the resulting standard instructions.

### Binomial search using standard instructions

Section 24 gives a separate program. [Its 51 instructions](frontier/Search.lean) use 13 registers. The only input is a graph with a budget, encoded as for the verifier with the label table initially blank. The program tries increasing budgets. At each vertex it tries keeping the vertex first, then deleting it if possible. For a fixed deletion set it [raises labels](frontier/Trial.lean) on arcs that violate the rank condition. A zero label records a deletion throughout the scan, so [the return code](frontier/Branch.lean) can recover the branch from the table itself.

Let $m$ count all arcs, including repetitions. Put $q=\min(k,n)$ and $W=(13m+2)(n(2n+2)+1)$. The word width is $\lfloor\log_2(n+m+1)\rfloor+2$. [The first halt](frontier/Guarantees.lean) occurs within

$$4n+10+(q+1)\left((W+21n+3)\sum_{j=0}^{q}\binom{n}{j}+5\right)$$

instructions. [The solver](frontier/Solve.lean) returns the table from the successful halt or reports failure. [The final memory theorem](frontier/Guarantees.lean#L140-L172) identifies every returned entry with cell $u+3$ at the halt. Its zeros give a minimum feedback vertex set within budget. The two searches agree on failure and minimum size, even when they select different sets. For $n\le kL(k)+232(k+1)$, the instruction count also satisfies the indexed deadline $2^{kL(k)+264(k+1)}(n+m+1)$. For larger graphs the binomial bound applies.

## Results in the graph-scan model

Given a finite directed graph and a natural number $k$, `DFVS.dfvs` returns a run with fields `out` and `work`. A successful answer is a **minimum** feedback vertex set and has size at most $k$. Failure is equivalent to there being no feasible set within budget. The same guarantees hold for labelled arc deletion via `DFVS.dfas`.

Put $N=n+m$. For vertex deletion $m$ counts adjacent ordered pairs, or all input arcs in the multigraph bound. For arc deletion $m$ counts distinct arc identities.

| Result | Lean entry point | Work bound in the graph-scan model |
| --- | --- | --- |
| Theorem 1, $k$ at least two | [`theorem1`](DFVS/Main.lean#L47-L51) | $2^{173kL(k)}N$ |
| Theorem 1, all budgets | [`theorem1_explicit`](DFVS/Main.lean#L40-L44) | $2^{3kL(k)+85(k+1)}N$ |
| Theorem 2, all budgets | [`theorem2`](DFVS/Main.lean#L55-L60) | $2^{kL(k)+83(k+1)}N$ |
| Vertex deletion including the labelled input scan | [`multigraph_scan`](DFVS/Main.lean#L205-L217) | $2^{kL(k)+84(k+1)}N$ |
| Disjoint compression, $h$ terminals with $h>0$ and budget $b$ | [`proposition9`](DFVS/Main.lean#L25-L37) | $2^{bL(h)+34(h+b+1)}N$ |
| Arc deletion, all budgets | [`corollary10`](DFVS/Main.lean#L91-L116) | $2^{kL(k)+86(k+1)}N$ |

See [`no_answer_iff`](DFVS/Main.lean#L62-L68) for the failure guarantee and [`multigraph`](DFVS/Main.lean#L71-L84) for the bound when we start with the adjacency relation of a multigraph. Loops are allowed.

### How the proof works

* We group the vertices of a known feedback vertex set by [depth](DFVS/Depth.lean). An [exchange argument](DFVS/Exchange.lean) lets us [recover a layer](DFVS/Layers.lean) from earlier choices. We [enumerate the choices](DFVS/Choices.lean) without knowing a solution and [check the resulting set](DFVS/Algorithm.lean) at the end of each branch.
* To count which terminals can remain reachable after deletions, we sum [integer weights](DFVS/Cut.lean) over [vertex boundaries](DFVS/Boundary.lean). We prove the [binomial bound](DFVS/Candidate.lean) of Theorem 11 and show that the maximum number of singleton sets for deletion budget $d$ is exactly $2^d$ using a [binary tree](DFVS/Tree.lean).
* In our preprint we apply the general recursive compression theorem of [Lokshtanov, Ramanujan and Saurabh](https://arxiv.org/abs/1609.04347). In Lean we prove the [decomposition for directed feedback vertex set](DFVS/Decompose.lean) directly. We [find two consecutive minimum cuts](DFVS/Select.lean) using one flow computation per round, set aside at most $4(k+1)^2$ vertices over all rounds of a split, and [solve the recurrence](DFVS/Full.lean).

The main theorems take no algorithmic hypotheses. We verify the graph searches used in the proof, including [reachability](DFVS/ReachScan.lean), [two-pass SCC labelling](DFVS/SCC.lean), [cycle detection](DFVS/Cycle.lean), [residual augmentation](DFVS/Augment.lean) and [the flow-to-cut reduction](DFVS/Network.lean).

### Meaning of the work bounds

The field `work` combines counts of graph visits with fixed charges for operations such as comparing sets. A scan of the input costs $N$. In disjoint compression, a traversal of a network with $d$ nodes and $w$ wires costs $d+2w$. Each cut query reserves three such charges to build the network and its two incidence tables, one for the reverse search, and one per augmenting-path test. The same search returns the sides and the number of tests. See [Flow](DFVS/Flow.lean) and [Network](DFVS/Network.lean).

For each ticket we charge for the nested mask choices, interval processing, and the final cycle test, even if an earlier ticket succeeds. [Visits](DFVS/Visits.lean) bounds the sum by twelve times a simpler [comparison bound](DFVS/Accounting.lean). [Measured](DFVS/Measured.lean) and [SplitCost](DFVS/SplitCost.lean) carry the charges through compression and recursive splitting. For labelled input, `DFVS.dfvsMulti` adds one input scan. A parallel arc contributes one visit even when its endpoints are already present.

The scan model assumes indexed adjacency lists, vertex marks and finite enumerations. The input to `dfvs` is a relation. In Lean we specify rows by filtering vertices and fix orders by classical choice. The counters do not measure the cost of evaluating these definitions.

## Individual machine programs and the mixed bound

Section 11 of the [manuscript](output/pdf/DFVS.pdf) gives bounded-word programs for several steps. A transition performs a fixed amount of register arithmetic and a bounded number of indexed reads and writes. We count transitions up to the first halt. The layout specified for each program is part of its input.

* [Parallel arcs](DFVS/RamInput.lean) are removed in exactly $n+8m$ transitions when the endpoint arrays are sorted by source. Targets within each row may appear in any order.
* [Reachability](DFVS/RamReach.lean) uses linked lists and a stack. We bound the total time to mark the reachable sets used by the [two cut filters](DFVS/RamFilter.lean). The comparisons between sets are separate.
* The [initial cycle test](DFVS/RamMain.lean#L212-L237) on indexed rows takes at most $4n+m+3$ transitions including scratch initialization. It [decides the instance](DFVS/RamMain.lean#L145-L154) if $k=0$ or the graph is acyclic. Otherwise it returns a vertex on a cycle.
* The [proposal verifier](DFVS/RamMachine.lean) reads a stream of deletion and terminal masks. It checks the masks and runs a [depth-first search](DFVS/RamCycle.lean) after each proposed deletion. It returns the first successful mask or reports failure. For $q$ proposals the first halt occurs within $1+q(10n+m+6)$ transitions.

We use the verifier in every disjoint compression call of `DFVS.Ram.hybrid`. The interpreter runs [the transition function](DFVS/RamMachine.lean#L30-L51) until it halts. Lean proves that [the count is exact](DFVS/RamMachine.lean#L176-L190), including when the verifier stops early. The remaining operations keep their original scan charges. For this **mixed cost**, [`Ram.hybrid_eq`](DFVS/RamMain.lean#L36-L38) proves equality of the returned sets, including the choice among tied minima, and [`Ram.hybrid_spec`](DFVS/RamMain.lean#L40-L54) gives the resulting bound

$$
\operatorname{work}(\mathrm{hybrid}(G,k))
\le 18\,\operatorname{work}(\mathrm{dfvs}(G,k))
\le 2^{kL(k)+88(k+1)}N.
$$

The verifier receives its proposals through a port. The indexed solver in Sections 12–18 generates the proposals itself. Its [mask interface](DFVS/RamEnd.lean) and [direct-address interface](DFVS/RamPhysical.lean) give [the same answer](DFVS/RamDriver.lean#L102-L130) even in a tie. Writing the result adds exactly $2n+4$ transitions on success and two on failure.

## Reproduce the checks

Use Python 3.9 or later and install Lean through [elan](https://github.com/leanprover/elan). The project pins Lean 4.33.1 in [lean-toolchain](lean-toolchain) and a specific mathlib revision in [lakefile.toml](lakefile.toml). From a fresh checkout, run

```sh
lake exe cache get
./check.sh
```

The check builds the library, verifies [fourteen regression proofs](Tests.lean), runs the executable tests and [the declaration audit](Audit.lean), and replays the compiled project with `leanchecker`. The audit checks every declaration of the DFVS library, including private and generated declarations, and rejects axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also follows the definitions reachable from each solver to detect accidental use of exhaustive specifications. No proof gaps or project axioms are used.

[IndexedTests.lean](IndexedTests.lean) runs the indexed solver, its first-halt driver and the array solver on 68 graph and budget pairs. It checks the results against independent exhaustive enumeration, including all two-vertex graphs at budgets zero through two. It tests a recursive split, cancellation of flow, nonzero initial memory, and overflow with a deliberately insufficient word width. It also checks a budget of $10^{30}$ on two vertices, 4,096 limb sums and 65 serial increments.

[RecTests.lean](RecTests.lean) compares the first-order driver with the original recursion on six inputs, including a nested split and a call with two nonempty children.

[ProgramAudit.py](ProgramAudit.py) inspects the generated C for the pinned Lean compiler. It checks references, recursive calls and the driver loop to catch unexpected computations in the executable definitions. This regression test follows syntactic references. It cannot resolve arbitrary dynamic calls and plays no role in the Lean proofs.

[MachineTests.lean](MachineTests.lean) covers every directed graph on three vertices, including loops, and every deletion mask. It compares the search with direct cycle enumeration, tests the initial decision for budgets zero and one, and checks the verifier's output and time from nonzero scratch memory. The audit checks ten routines, including the transition functions, for independence from `Classical.choice`. The termination proof for the stream interpreter uses classical reasoning. Its [result and elapsed time](DFVS/RamMachine.lean#L257-L261) agree with `RamStream.consume`, one of the ten checked routines.

To inspect the public results in a Lean file, use

```lean
import DFVS

#check DFVS.Indexed.WordRAM.physical
#check DFVS.Indexed.WordRAM.solve_spec
#print axioms DFVS.Indexed.WordRAM.solve_spec
#check DFVS.theorem2
#check DFVS.corollary10
#check DFVS.Ram.hybrid_eq
#check DFVS.RamStream.halted_iff
#print axioms DFVS.theorem2
```

### Reproduce the Word-RAM proofs

Run `./frontier/check.sh` from the project root. It builds the local programs, checks axiom dependencies, runs the CSLib interpreter and replays all 444 [local modules](frontier/modules.txt) and their twelve upstream modules in the Lean kernel. See [the separate verification record](frontier/verification.txt). The [tests](frontier/Tests.lean) cover 3,136 combinations of two-vertex graphs, budgets and certificate vectors, the solver's outputs, five exact verifier runtimes and the stack pointer boundary.

[SearchTests.lean](frontier/SearchTests.lean) checks 83 inputs against an independent search that enumerates subsets and repeatedly removes sinks. It includes graphs with repeated arcs, the empty graph and budgets up to $10^{30}$. [ControlTests.lean](frontier/ControlTests.lean) exercises nested returns and 65 pairs of child restrictions. [MergeTests.lean](frontier/MergeTests.lean) checks all four combinations of child success bits, including the instruction count and preserved cells.

[DedupTests.lean](frontier/DedupTests.lean) checks 260 inputs through graph packing and controller setup. [SlotsTests.lean](frontier/SlotsTests.lean) checks nested calls with scripted split and reply data. [SubsetTests.lean](frontier/SubsetTests.lean) compares the order of 3,045 masks and checks restoration of the full address space. [GuessGuardTests.lean](frontier/GuessGuardTests.lean) checks 769 runs, including 657 comparisons with the indexed calculation. [RestorationTests.lean](frontier/RestorationTests.lean) runs the programs in sequence on eight merges, with 30 guesses and 22 tests. It checks all 2,576 protected words after each restoration.

[RawTests.lean](frontier/RawTests.lean) runs the controller and data programs together on 56 inputs, including every two-vertex graph at budgets zero, one and two. The driver reads the actual registers, masks and archived graph records. This driver still calls the indexed pivot, split rounds and disjoint computation and checks the decoded answer against the indexed search. The test driver supplies the calls and register handoffs. It contributes no hypotheses to the theorems.

To inspect the statements in Lean, run `./frontier/env.sh lean --stdin` with this input.

```lean
import EndWidth
#check DFVS.Flat.EndPoint.dfvs
#print DFVS.Flat.EndSpec.Exact
#print axioms DFVS.Flat.EndPoint.dfvs
#check DFVS.Flat.EndPoint.fixed
#check DFVS.Flat.EndPoint.size
#check DFVS.Flat.EndPoint.nonempty
#check DFVS.Flat.Slots.joint
#check DFVS.Flat.Raw.solver
#print axioms DFVS.Flat.Raw.solver
```

To compare the 51-instruction binomial program against all 512 directed graphs on three vertices at budgets zero through three, run the longer test separately.

```sh
./frontier/env.sh lean --run frontier/SearchTests.lean --three
```

The main Lake build is independent of CSLib. The first Word-RAM build uses `curl` to fetch only the required files from [CSLib](https://github.com/leanprover/cslib/tree/563b555c8d96cd552e9943adf7bf560801c12603) and [CSLib Frontier v4.37.0](https://github.com/cslib-community/cslib-frontier/tree/f0eaf35eb76b91b54f5f62da8358e3f423a724d5). [The preparation script](frontier/prepare.py) checks SHA-256 digests and builds the modules locally under `.lake/dfvs-frontier/`. It keeps the project's Lean 4.33.1 toolchain. It omits linter and tactic imports, adjusts a mathlib import path and keeps only the required prefixes of `RelatesInSteps` and `Allocation`. The Word-RAM instruction semantics, heap and list-array proofs are unchanged.

To cache the sources in advance and then work offline, run

```sh
python3 frontier/prepare.py --fetch-only
DFVS_FRONTIER_OFFLINE=1 ./frontier/check.sh
```

After the build, run `./frontier/env.sh lean --stdin` with the following input to try the verifier on two copies of a loop.

```lean
import Frontier

#eval DFVS.Flat.check [(0,0),(0,0)] 1 #v[0]  -- some (1, 31)
#eval DFVS.Flat.check [(0,0),(0,0)] 0 #v[0]  -- some (0, 11)
#check DFVS.Flat.solver
```

To run the 51-instruction search, use the same command with the following input. The second number counts instructions through the halt. Fuel and the counter belong to the Lean interpreter.

```lean
import Guarantees

def trial (k : Nat) :=
  let (ans, t) := DFVS.Flat.Search.solve (n := 1) [(0,0)] k
  (ans.map Vector.toList, t)

#eval trial 0   -- (none, 83)
#eval trial 1   -- (some [0], 166)
#check DFVS.Flat.Search.solve_spec
#check DFVS.Flat.Search.halt_table
#check DFVS.Flat.Search.agrees
#check DFVS.Flat.Search.within_deadline
```

## Rebuild the manuscript

Run `./paper/build.sh` with Python 3.9 or later and a TeX Live installation including pdfLaTeX, New TX, graphicx, marginnote, xurl, titlesec, microtype and the AMS packages. This command also builds the Word-RAM modules and uses the same cache and offline option. [Index.lean](paper/Index.lean) reads declaration ranges from the compiled environment and uses Lean's parser to locate each theorem statement and proof. [index.py](paper/index.py) checks manuscript references and generates both the source index and the PDF hyperlinks. Intermediate files go to the ignored `tmp/pdfs/` directory. The final PDF is tracked at [output/pdf/DFVS.pdf](output/pdf/DFVS.pdf).

After a build, run `python3 paper/check_pdf.py` with Poppler and MuPDF installed. It checks the file names and line ranges printed in the margin against the Lean parser output and the actual links under each row of the PDF.

## License

The original code and the manuscript in this repository are distributed under the [MIT License](LICENSE). The source article is cited separately and is not included. Lean and mathlib retain their own licenses. The external [CSLib](https://github.com/leanprover/cslib/blob/563b555c8d96cd552e9943adf7bf560801c12603/LICENSE) and [CSLib Frontier](https://github.com/cslib-community/cslib-frontier/blob/v4.37.0/LICENSE) files are Apache-2.0 dependencies. They remain outside the repository. The local cache preserves their license files, copyright headers and the Frontier [NOTICE](https://github.com/cslib-community/cslib-frontier/blob/v4.37.0/NOTICE).
