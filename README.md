# Directed feedback sets in Lean 4

[Manuscript (PDF)](output/pdf/DFVS.pdf) · [Lean statements](DFVS/Main.lean) · [Declaration index](paper/DECLARATIONS.md) · [Verification record](verification.txt)

We used OpenAI's GPT-Astra 6.3 to formalize our preprint [*A Nearly Single-Exponential Algorithm for Directed Feedback Vertex Set*](https://hexagonmath.org/2612.01896) in Lean 4. We also formalized the reduction to directed feedback arc set. The [manuscript](output/pdf/DFVS.pdf) follows the Lean proofs. In its right margin, click a file name or line range under **Statement**, **Proof** or **Definition** to open that part of the Lean source on GitHub.

## Independent work

Daniel Lokshtanov, M. S. Ramanujan and Saket Saurabh independently obtained a $2^{O(k(1+\log^{\ast} k))}(n+m)$-time algorithm for Directed Feedback Vertex Set in [*When Recursion is Better than Permutation: Breaking the Factorial Barrier for Directed Feedback Vertex Set*](https://arxiv.org/abs/2612.23251) (arXiv:2612.23251).

## What Lean proves

Given a finite directed graph and a natural number $k$, `DFVS.dfvs` returns a run with fields `out` and `work`. A successful answer is a **minimum** feedback vertex set and has size at most $k$. Failure is equivalent to there being no feasible set within budget. The same guarantees hold for labelled arc deletion via `DFVS.dfas`.

Let $N=n+m$ and let $L(k)$ be the iterated binary logarithm, with $L(0)=L(1)=0$. For vertex deletion $m$ counts adjacent ordered pairs, or all input arcs in the multigraph bound. For arc deletion $m$ counts distinct arc identities.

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

### Which costs count machine transitions?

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

Theorem 2 still has coefficient 83 in the scan model. **A word-RAM time bound for the full solver remains open in this formalization.** In particular, choosing vertex orders, building indexed subgraphs, generating tickets and proposals, computing flows and splitting the graph still require implementations with time bounds. The verifier receives its inputs through a port and never stores the total number of tickets in a word. The surrounding solver is noncomputable.

## Reproduce the checks

Install Lean through [elan](https://github.com/leanprover/elan). The project pins Lean 4.33.1 in [lean-toolchain](lean-toolchain) and a specific mathlib revision in [lakefile.toml](lakefile.toml). From a fresh checkout, run

```sh
lake exe cache get
./check.sh
```

The check builds the library, verifies [fourteen regression proofs](Tests.lean), runs [executable tests](MachineTests.lean) and [the audit](Audit.lean), and replays the compiled project with `leanchecker`. The audit checks every project declaration, including private and generated declarations, and rejects axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also follows the definitions reachable from each solver to detect accidental use of exhaustive specifications. No proof gaps or project axioms are used.

The executable tests cover every directed graph on three vertices, including loops, and every deletion mask. They compare the search with direct cycle enumeration, test the initial decision for budgets zero and one, and check the verifier's output and time from nonzero scratch memory. The audit checks ten routines, including the transition functions, for independence from `Classical.choice`. The termination proof for the stream interpreter uses classical reasoning. Its [result and elapsed time](DFVS/RamMachine.lean#L257-L261) agree with `RamStream.consume`, one of the ten checked routines.

To inspect the public results in a Lean file, use

```lean
import DFVS

#check DFVS.theorem2
#check DFVS.corollary10
#check DFVS.Ram.hybrid_eq
#check DFVS.RamStream.halted_iff
#print axioms DFVS.theorem2
```

## Rebuild the manuscript

Run `./paper/build.sh` with Python 3.9 or later and a TeX Live installation including pdfLaTeX, New TX, marginnote, xurl, titlesec, microtype and the AMS packages. [Index.lean](paper/Index.lean) reads declaration ranges from the compiled environment and uses Lean's parser to locate each theorem statement and proof. [index.py](paper/index.py) checks manuscript references and generates both the source index and the PDF hyperlinks. Intermediate files go to the ignored `tmp/pdfs/` directory. The final PDF is tracked at [output/pdf/DFVS.pdf](output/pdf/DFVS.pdf).

## License

The original code and the manuscript in this repository are distributed under the [MIT License](LICENSE). The source article is cited separately and is not included. Lean and mathlib are external dependencies and retain their own licenses.
