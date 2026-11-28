# Statement and implementation audit — November 20, 2026

The target is `mor-skeleton/main.tex`. Its November 20 version retains the
harmonic-feedback parameters and upper-bound statements from November 17.
Lean writes `L` for the depth called `ell₀` in the revised manuscript.

The completed implementation passes `python3 verify.py`: the full build,
the `--trust=0` dependency audit, and the source proof-marker scan.
The result and 91 source hashes are recorded in `verification/`.
A fresh empty-context readback and subsequent manuscript comparison are
also complete, as described below.

## Public statements

`TightBound.full_formalization` packages the upper bounds, concrete
implementation resource bounds, count-process correspondence, and the
balanced existential corollary.

| Manuscript condition or conclusion | Formal statement or definition |
|---|---|
| Every integer `m ≥ 2` | `hm : 2 ≤ m` |
| Arbitrary fixed initial supplies in `[0,1]` | Universally quantified `s₀ : SpatialState m` |
| `L = ceil(log₂ m)`, `n = 2^L`, `a = 48L` | `treeDepth`, `leafCount`, `parameterA` |
| Replace original supplies, then run the specified policy | `Implementation.refreshRun`, `CertifiedState.refreshRun_eq_initialState`, `policyModel` |
| Independent uniform demands and replenishments | `fullLaw`, the uniform noise product, and `ImplementationTrajectory.Model.trajectoryLaw` |
| One policy and probability law for all horizons | `policyModel` and `fullLaw` have no horizon parameter |
| Expected average distance for `T ≥ m²` | `expected_average_distance_le_log` |
| Expected empirical RMS for `T ≥ m³` | `expected_rms_distance_le_log`; square root inside expectation |
| Universal cost constant | `universalConstant = 144 / Real.log 2` |
| One favorable initial spatial law for every positive horizon | `balanced_initial_inventory`; the existential law precedes the universal horizon |
| Equal counts suffice when `n ∣ m` | Public `equal_counts_average_expected_squared_cost_le`, with `RightBoundary.count` |
| `O(log m)` operations in every period | Actual `Implementation.step` and `refreshInsert` work, bounded by `(180 / log 2) log m` |
| `O(m)` memory | Actual representation and peak accounts: persistent `15m`, main-phase peak `69m`, replacement peak `54m` |

Both cost conclusions use actual supply coordinates and the label selected
by the implementation. Replacement overwrites that same label. The
balanced results run the same main-phase policy directly, without the
initial replacement phase.

## Exact policy and boundary convention

The public model carries certified cached counts, linked lists of supply
labels, and live coordinates. The lists partition the labels and contain
no duplicates. Their labels agree with the coordinates' half-open cells.
The physical state update preserves these invariants.

`RightBoundary.cell i` is `[i/n,(i+1)/n)`, with `1` included in the last
cell. `RightBoundary.leaf_eq_iff_mem_cell` proves exact membership, so
fixed supplies on a dyadic boundary have the manuscript's right-hand
assignment. The implementation's replenishment locator agrees with this
assignment by `Implementation.arrival_value`.

`RightBoundary.selectedIndex` uses the strict comparison `u < qLeft`.
`Implementation.CountTree.select_value` identifies the executed descent
with this selector; `CountTree.massTree_eq_stateDyadicMass` identifies the
cached-count mass tree with the harmonic deletion rule. The selected supply
is the leaf list's head. `CertifiedState.step_raw` identifies the certified
physical transition with the charged raw program's returned state.

Reflection is used internally to prove the half-open assignment and uniform
replenishment law. The final process is not an alternative reflected
process. The manuscript specifies demand traversal on `[0,1)`; the null
endpoint `u = 1` is totalized by routing selection through `0`. The actual
cost continues to measure distance to the true demand. This gives a valid
total policy while preserving every expectation under uniform arrivals.

The earlier example `m = 2`, supplies `(0,1/2)`, now has counts `(1,1)`
under the public equal-count hypothesis. The older left-assignment theorem
in `BalancedProcess.lean` remains a support result, not the public
equal-count endpoint.

## Resource correspondence

The resource statements now concern the implementation's evaluated `Run`
results, rather than only the former budget expressions in `Complexity.lean`.
The model charges real arithmetic, comparisons, array and pointer access,
and list operations. The harmonic expression has an explicit evaluation
and operation count. Work accumulates along the actual recursive branches
of selection, list lookup, deletion, insertion, and replenishment location.

The derived bounds are:

| Quantity | Bound |
|---|---|
| Main-phase `step.work` | `56L + 27` |
| Replacement `refreshInsert.work` | `16L + 10` |
| Either period's parameterized work | `(180 / log 2) log m` |
| Persistent raw storage | `15m` words |
| Main-phase peak storage | `69m` words |
| Replacement-phase peak storage | `54m` words |

`CountTree.words` counts cached counts, child and list pointers, and live
list cells. `storage` adds the coordinate array. The peak accounts also
include intermediate representations and a recursive continuation-frame
account. Certification proofs, ghost leaf labels, and probability laws are
not stored by the raw program. Their erasure is supported by the exact
`step_raw` correspondence.

Each replenishment in the first `m` periods is inserted immediately.
`refreshRun_eq_initialState` proves equality of both the final coordinates
and list representation with the stochastic main-phase initial state.
There is no uncharged rebuild at period `m`.

These claims are within the specified real-RAM/pointer model. They do not
assert a wall-clock bound, a bit-complexity bound, or performance of the
Lean compiler's runtime representation.
The model prepares fixed dyadic offsets and the empty tree before the first
period. Offset reads and their reserved word storage are charged; setup,
generation of external random inputs, and sampling the balanced initial
law are outside the per-period operation theorem.

## Analytic proof correspondence

| Manuscript component | Lean result or module |
|---|---|
| Feasible harmonic routing | `TreePolicy` invariant and occupied/empty leaf mass lemmas |
| Local Bellman constant `1/30` | `Local.local_bellman_inequality` |
| Local rate constant `3/4` | `Local.local_rate_inequality` |
| Tree telescope | `TreePolicy.deterministic_aggregate_estimate` |
| Exact harmonic-potential drift | `Dynamics.kernel_drift_eq_stateDrift_sub_stateRemainder` |
| Endpoint-potential energy inequality | `Dynamics.master_energy_estimate` |
| Finite-horizon energy bound | `Dynamics.parameterized_finite_transport_energy_estimate` |
| Stationary energy bound | `Dynamics.stationary_energy_estimate` |
| Transport cancellation | `Transport.expected_haarL2_eq_transportEnergy` |
| Actual list-head squared cost | `ImplementationCost.lean`, `ImplementationReward.lean` |
| Physical count kernel equals the finite count kernel | `CertifiedState.model_kernel_count` |
| One trajectory law and all-arrival cost bounds | `ImplementationTrajectory.lean`, `ImplementationBounds.lean`, `ImplementationFull.lean` |
| Sharp balanced bound and right-cell equal-count case | `ImplementationPolicy.lean` |

The analytic transport bounds apply to every valid fixed within-cell
representative. `representativeConfiguration` allows the existing
arbitrary-representative lemmas to be instantiated with actual list heads.
This is a proof adapter; it does not replace the final costs or physical
inventory by the auxiliary configuration.

The balanced existential witness remains the uniform law on all global
harmonic-potential maximizers, realized at cell midpoints. Its symmetry and
maximality remove the endpoint-potential penalty, yielding the displayed
`sqrt(5/3)` constant for all positive horizons. The manuscript's recursive
fair-split construction is a different witness for the same existential
statement. The equal-count result is proved separately and now uses the
manuscript partition exactly.

## Historical independent review

The earlier empty-context agent saved
`verification/independent-english-readback.md` before consulting the
manuscript, then wrote `verification/independent-statement-audit.md`.
Those files and their probes are preserved unchanged as records of that
revision.

That review accepted the principal cost and energy statements and the
existential balanced corollary. It identified two qualifications: resource
budgets lacked an implementation bridge, and the equal-count hypothesis
used a different boundary convention. The new charged implementation,
physical-step correspondence, and exact half-open equal-count statement
address those objections.

The fresh review saved `verification/exact-policy-english-readback.md`
before reading the manuscript, then compared the statements in
`verification/exact-policy-statement-audit.md`. It confirmed the upper
bounds and the paper's asymptotic resource claims under the declared
real-RAM model. It identified omitted bookkeeping for returned leaf
indices and offset-table reads; both were explicitly charged before the
final verification run. The original readback remains unchanged, while
the comparison records the final `56L+27` and `16L+10` counters and source
digests. The endpoint, balanced-witness, and execution-model qualifications
are recorded there as well.

## Verification and dependencies

Run `python3 verify.py` to generate:

- `verification/build.log`: complete Lake build output.
- `verification/axioms.log`: theorem types and enforced transitive axiom checks.
- `verification/lean-version.log`: compiler version.
- `verification/source-hashes.json`: hashes of sources, transitive local
  dependencies, configuration, verifier, and target manuscript.
- `verification/result.json`: timestamp and summary of a successful run.

The audit runs `lake env lean --trust=0 Audit.lean` and rejects assumptions
outside `propext`, `Classical.choice`, and `Quot.sound`. The source scan
rejects proof placeholders and unapproved axiom/unsafe declarations.
Existing style or deprecation warnings do not themselves fail the build.

This workspace uses Lean 4.33.1, pinned Mathlib, and the local parent `fd1d`
package. The parent directory is required to rebuild. The generic
squared-quantile identity imported from the V5 library has no V5-policy
premise. No independent external proof checker is claimed.

## Remaining scope

The matching lower bound attributed to Kanoria is neither formalized nor
assumed as an axiom. The disabled limiting-cost remark, heuristic scale
calculations, and taxi interpretation remain outside the theorem bundle.
