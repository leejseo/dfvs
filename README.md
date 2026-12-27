# Directed feedback sets in Lean 4

[Proof companion (PDF)](output/pdf/DFVS.pdf) · [Lean statements](DFVS/Main.lean) · [Declaration index](paper/DECLARATIONS.md) · [Verification record](verification.txt)

This repository formalizes the directed feedback vertex set algorithm in Jongseo Lee's [*A Nearly Single-Exponential Algorithm for Directed Feedback Vertex Set*](https://hexagonmath.org/2612.01896). It includes the reduction to directed feedback arc set. The [companion manuscript](paper/main.tex) follows the Lean proof. Clicking a declaration in the PDF opens its source range on GitHub.

## What Lean proves

Given a finite graph and a natural number $k$, `DFVS.dfvs` returns a run with fields `out` and `work`. A successful answer is a **minimum** feedback vertex set and has size at most $k$. Failure is equivalent to there being no feasible set within budget. The same guarantees hold for labelled arc deletion via `DFVS.dfas`.

Let $N=n+m$ and let $L(k)$ be the iterated binary logarithm, with $L(0)=L(1)=0$. For vertex deletion $m$ counts adjacent ordered pairs, or all input arcs in the multigraph bound. For arc deletion $m$ counts distinct arc identities.

| Result | Lean entry point | Work bound in the graph-scan model |
| --- | --- | --- |
| Theorem 1, $k$ at least two | [`theorem1`](DFVS/Main.lean#L47-L51) | $2^{173kL(k)}N$ |
| Theorem 1, all budgets | [`theorem1_explicit`](DFVS/Main.lean#L40-L44) | $2^{3kL(k)+85(k+1)}N$ |
| Theorem 2, all budgets | [`theorem2`](DFVS/Main.lean#L55-L60) | $2^{kL(k)+83(k+1)}N$ |
| Disjoint compression, $h$ terminals with $h>0$ and budget $b$ | [`proposition9`](DFVS/Main.lean#L25-L37) | $2^{bL(h)+34(h+b+1)}N$ |
| Arc deletion, all budgets | [`corollary10`](DFVS/Main.lean#L91-L116) | $2^{kL(k)+86(k+1)}N$ |

See [`no_answer_iff`](DFVS/Main.lean#L62-L68) for the failure guarantee and [`multigraph`](DFVS/Main.lean#L71-L84) for parallel arcs in vertex deletion. Loops are allowed.

### Proof choices

* [Depth layers](DFVS/Depth.lean), [exchange](DFVS/Exchange.lean) and [local recovery](DFVS/Layers.lean) yield a successful sweep. [Finite tickets](DFVS/Choices.lean) encode a search independent of that witness. The [traversal](DFVS/Algorithm.lean) can defer consistency checks to the final state.
* [Vertex boundaries](DFVS/Boundary.lean) and [integer weights](DFVS/Cut.lean) give the sharp terminal count by finite sums. The [candidate family](DFVS/Candidate.lean) satisfies the binomial bound in Theorem 11. A [binary tree construction](DFVS/Tree.lean) proves that the singleton maximum is exactly $2^d$.
* The source invokes a recursive compression theorem of [Lokshtanov, Ramanujan and Saurabh](https://arxiv.org/abs/1609.04347). Here a [direct DFVS decomposition](DFVS/Decompose.lean) uses consecutive minimum sides, a quadratic separator allowance and [a median scan](DFVS/Select.lean). [The resulting recurrence](DFVS/Full.lean) proves the needed bound directly. The library does not assert a separate proof of the cited general transformation for arbitrary compression routines.

The main theorems take no algorithmic hypotheses. The project proves the graph searches, including [reachability](DFVS/ReachScan.lean), [two-pass SCC labelling](DFVS/SCC.lean), [cycle detection](DFVS/Cycle.lean), [residual augmentation](DFVS/Augment.lean) and [the flow-to-cut reduction](DFVS/Network.lean).

### Meaning of the work bounds

The theorems concern the mathematical work counters defined in the library. The model counts graph visits and allows fixed charges for finite-set operations, searches, enumeration and bookkeeping. It uses indexed adjacency and incidence lists, vertex marks and finite enumerations. See [Accounting](DFVS/Accounting.lean), [Visits](DFVS/Visits.lean), [Measured](DFVS/Measured.lean) and [SplitCost](DFVS/SplitCost.lean).

The development uses classical finite choices and noncomputable definitions. It does not provide an extracted solver, a machine-level bit-cost proof or a running-time guarantee for Lean's evaluator. In particular, filtering a finite universe can specify an input adjacency list independently of how a concrete runtime stores it.

## Reproduce the checks

Install Lean through [elan](https://github.com/leanprover/elan). The project pins Lean 4.33.1 in [lean-toolchain](lean-toolchain) and a specific mathlib revision in [lakefile.toml](lakefile.toml). From a fresh checkout, run

```sh
lake exe cache get
./check.sh
```

The check builds the library, verifies [seven regression proofs](Tests.lean), runs [the audit](Audit.lean) and replays the compiled project with `leanchecker`. The audit checks every project declaration, including private and generated declarations, and rejects axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`. It also follows the definitions reachable from each solver to detect accidental use of exhaustive specifications. No proof gaps or project axioms are used.

To inspect the public results in a Lean file, use

```lean
import DFVS

#check DFVS.theorem2
#check DFVS.corollary10
#print axioms DFVS.theorem2
```

## Rebuild the companion

Run `./paper/build.sh` with Python 3.9 or later and a TeX Live installation including pdfLaTeX, New TX, xurl, titlesec, microtype and the AMS packages. [Index.lean](paper/Index.lean) reads declaration ranges from the compiled environment. [index.py](paper/index.py) checks manuscript references and generates both the source index and the PDF hyperlinks. Intermediate files go to the ignored `tmp/pdfs/` directory. The final PDF is tracked at [output/pdf/DFVS.pdf](output/pdf/DFVS.pdf).

## License

The original code and the new companion manuscript in this repository are distributed under the [MIT License](LICENSE). The source article is cited separately and is not included. Lean and mathlib are external dependencies and retain their own licenses.
