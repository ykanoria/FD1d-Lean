# FD1d harmonic-feedback proof — November 20 manuscript

This Lean project formalizes the **upper-bound argument, balanced-inventory
corollary, and resource bounds for the manuscript's concrete policy** in
`mor-skeleton/main.tex`.

The parameters are `L = ⌈log₂ m⌉`, `n = 2^L`, and `a = 48L`. The policy
replaces the original `m` supplies in a fixed order, then runs harmonic
feedback. For arbitrary initial coordinates and independent uniform
demands and replenishments, it has:

- expected average matching distance at most `C log m / m` for `T ≥ m²`;
- expected empirical RMS distance at most the same bound for `T ≥ m³`;
- at most `(180 / log 2) log m` charged operations per period;
- at most `69m` words in the peak storage account.

The cost constant is `C = 144 / Real.log 2`. One deterministic policy and
one probability law serve all horizons, and all initial replacement costs
are included. The RMS theorem takes the square root **before** expectation.

The main endpoint is `TightBound.full_formalization`. Its cost theorems are
`TightBound.expected_average_distance_le_log` and
`TightBound.expected_rms_distance_le_log`.

## The actual implementation

`TightBound.policyModel` uses `Implementation.CertifiedState.model`.
The stored tree caches subtree counts, each leaf contains a linked list of
supply labels, and an array stores their coordinates. The algorithm
descends left on the strict comparison `u < qLeft`, takes the selected
list's head, and replaces that same supply by the replenishment.

Supply cells are `[i/n,(i+1)/n)`, with `1` included in the final cell.
`RightBoundary.leaf_eq_iff_mem_cell` proves this assignment exactly,
including deterministic supplies on dyadic boundaries.
Reflection is a proof technique for the cell assignment and its uniform
law; the final process directly executes the manuscript policy.
The manuscript's demand traversal specifies `u ∈ [0,1)`. Its null endpoint
`u = 1` is totalized by using `0` for selection, while the paid distance is
still measured to the actual demand.

The operation bound is for an explicit real-RAM/pointer cost model:
arithmetic, comparisons, array access, pointer access, and list operations
are charged within the recursive program. The main phase costs at most
`56L + 27` operations and initial insertion at most `16L + 10`. Both imply
the logarithmic bound above. Persistent storage is at most `15m` words;
the peak accounts include intermediate representations and continuation
frames, giving `69m` in the main phase and `54m` during replacement.
These are formal bounds for the specified computational model, not timings
or bit-complexity bounds for Lean's evaluator.
Fixed dyadic offsets are prepared with the empty tree before the first
period; their reads and storage are included. The per-period bounds exclude
that initial allocation and the generation of the external random inputs.

The first `m` replenishments are inserted immediately. Their final list
order and coordinates equal the initial state of the main-phase process;
there is no uncharged rebuild at the phase boundary.

## Balanced initial inventory

`TightBound.balanced_initial_inventory` proves that one initial spatial
probability law, chosen independently of the horizon, satisfies

```text
sqrt ((1/T) ∑ₜ E[rₜ²]) ≤ 1/m + sqrt(5/3) · a/m       for every T ≥ 1.
```

This uses the same list-head policy without the replacement phase.
The public equal-count theorem is
`TightBound.equal_counts_average_expected_squared_cost_le`.
Its hypothesis uses `RightBoundary.count`, so it covers arbitrary supply
positions with equal counts in the manuscript's cells, including boundary
points.

The existential witness is the uniform law on global harmonic-potential
maximizers, realized by supplies at cell midpoints. This is a valid witness
for the manuscript's existence claim; it need not be identified with the
recursive fair-split construction used in the paper's proof.

## Verification

The completed implementation passes the full build and axiom audit.
The successful run and 91 source hashes are recorded in `verification/`.
Reproduce the checks with:

```sh
python3 verify.py
```

The project uses Lean 4.33.1 and pinned Mathlib v4.33.1. The script runs
`lake build`, checks `Audit.lean` with `--trust=0`, rejects proof placeholders
in project sources, and records hashes of the manuscript, project sources,
and imported local `FD1D` sources. Logs and results are in `verification/`.
The axiom audit rejects dependencies outside `propext`, `Classical.choice`,
and `Quot.sound`.

The historical blind readback and independent statement audit in
`verification/independent-english-readback.md` and
`verification/independent-statement-audit.md` concern the earlier revision.
They are preserved unchanged. The fresh empty-context readback is
`verification/exact-policy-english-readback.md`; its subsequent manuscript
comparison is `verification/exact-policy-statement-audit.md`.
That review confirms the upper-bound statements and the resource claims
under the declared model. Its index-bookkeeping findings were corrected
before final verification; the comparison records the final counters.
See `AUDIT.md` for the correspondence and scope.

## Source map

| Manuscript argument | Lean module |
|---|---|
| Harmonic split, feasibility, local inequalities | `Local.lean`, `LocalAlgebra.lean`, `TreePolicy.lean` |
| Tree telescopes and exact harmonic drift | `TreeEstimates.lean`, `Dynamics.lean` |
| Endpoint-potential and finite-horizon energy bounds | `Energy.lean` |
| Symmetry, transport cancellation, actual-cost envelope | `Symmetry.lean`, `Transport.lean`, `QuantileSquared.lean`, `SquaredCost.lean` |
| Exact half-open cells and strict traversal | `BoundaryConvention.lean`, `BoundaryImplementation.lean` |
| Charged cached-tree/list implementation | `Implementation.lean` |
| Cache, list, and physical-state invariants | `ImplementationInvariants.lean`, `ImplementationRefinement.lean`, `ImplementationState.lean` |
| Measurable implementation and actual list-head cost | `ImplementationMeasurable.lean`, `ImplementationCost.lean`, `ImplementationReward.lean` |
| Count-kernel correspondence and one infinite trajectory law | `ImplementationKernel.lean`, `ImplementationTrajectory.lean` |
| Initial replacement, exact terminal state, and memory | `ImplementationRefresh.lean`, `ImplementationMemory.lean` |
| Expected mean, RMS, and all-arrival bounds | `ImplementationBounds.lean`, `ImplementationFull.lean` |
| Maximal-potential initialization | `Balanced.lean`, `BalancedProcess.lean`, `ImplementationInitialization.lean` |
| Concrete-policy bounds and balanced/equal-count results | `ImplementationPolicy.lean` |
| Public theorem bundle and explicit parameters | `Main.lean`, `Parameters.lean`, `Arithmetic.lean` |

All filenames in the table are under `TightBound/`.
`BalancedProcess.lean` and the older continuous-process modules remain
support libraries. The public bounds use the concrete implementation model.
Analytic lemmas allowing arbitrary valid within-cell representatives are
instantiated with the executed list heads.

## Dependencies and scope

This workspace depends on the existing `fd1d` package in `..`; retain the
parent `FD1d` directory when rebuilding. Its finite-tree, Markov-kernel,
harmonic-potential, and measure-theoretic infrastructure is reused.
The generic squared-quantile identity imported from
`FD1D.V5.QuantileSquared` has no V5-policy premise. The potential-maximizer
construction is adapted from `FD1D/V5/Balanced.lean`; the current harmonic
policy and constants determine the energy and matching-cost bounds.

The matching lower bound cited from Kanoria is **neither reproved nor
postulated as an axiom here**. The stationary energy estimate is included.
The disabled limiting-cost remark, heuristic scale calculations, and taxi
interpretation remain outside the main theorem bundle.
