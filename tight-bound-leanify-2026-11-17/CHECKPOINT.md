# Session checkpoint — November 20, 2026

Target: the November 20 `mor-skeleton/main.tex`, with the manuscript's exact
half-open-cell, strict-descent, list-head policy and its resource bounds.
The implementation revision is complete. The frozen final sources pass
`python3 verify.py`, with the result and 91 source hashes in `verification/`.

## Current implementation

- Main cost targets remain expected mean distance for `T ≥ m²` and expected
  empirical RMS for `T ≥ m³`, from arbitrary fixed initial coordinates, with
  universal constant `144 / Real.log 2`.
- `policyModel` uses `Implementation.CertifiedState.model`: actual cached
  tree counts, list heads, and coordinates, with a physical step that erases
  exactly to the charged raw `Implementation.step`.
- `RightBoundary` proves the exact manuscript cells `[i/n,(i+1)/n)`, with
  `1` included in the last cell. The public equal-count theorem uses these
  counts, including arbitrary deterministic boundary supplies.
- The executed demand descent is strict `<`. The null demand endpoint `1`
  is totalized through selection coordinate `0`; actual cost still uses the
  original demand. Reflection is only an internal proof technique.
- `ImplementationRefresh.lean` inserts replenishments during each initial
  replacement period. Its final lists and coordinates equal `initialState`;
  no rebuild is performed at the phase boundary.
- Work is derived from the recursive program: main phase `56L + 27`,
  replacement `16L + 10`, and at most `(180 / log 2) log m` per period under
  the main parameters.
- Storage counts actual raw records and peak temporary representations:
  persistent `15m`, main-phase peak `69m`, and replacement peak `54m`.
  These bounds use the explicit real-RAM/pointer model.
- Concrete count-kernel and cost-envelope bridges transfer the existing
  energy and transport estimates to this same implementation.
- The balanced law remains the uniform law on harmonic-potential
  maximizers, realized at midpoints. The all-horizon result and right-cell
  equal-count special case use the concrete list-head policy.

The older continuous-process and `BalancedProcess.lean` modules remain
analytic support. The final public endpoints use the implementation model.

## Verification and review

```sh
python3 verify.py
```

The full verifier builds the project, audits theorem dependencies with
`--trust=0`, scans for proof placeholders, and records sources and logs in
`verification/`. The permitted axiom list is `propext`, `Classical.choice`,
and `Quot.sound`. Full verification of the current revision passes.

The earlier empty-context readback and manuscript comparison remain
unchanged in `verification/independent-english-readback.md` and
`verification/independent-statement-audit.md`. Their resource-budget and
boundary objections are addressed by the new implementation.
The fresh empty-context readback and manuscript comparison are complete in
`verification/exact-policy-english-readback.md` and
`verification/exact-policy-statement-audit.md`. The review found two
primitive-accounting omissions, both corrected before the final build,
and confirmed the upper bounds and stated real-RAM resource claims.

The project requires the local parent `fd1d` package; transitive local
sources are included in the verification hashes.

## Scope

The external lower bound cited from Kanoria is neither reproved nor
introduced as an axiom. Runtime claims are for the declared real-RAM/pointer
semantics, not Lean evaluator timings or bit complexity. The manuscript's
disabled limiting-cost remark, heuristic discussion, and taxi interpretation
are outside the public theorem bundle.
