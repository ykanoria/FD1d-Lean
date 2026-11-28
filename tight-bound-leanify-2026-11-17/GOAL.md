# Lean formalization goal

Formalize and verify the November 20, 2026 upper-bound argument in
`mor-skeleton/main.tex`, using its harmonic-feedback policy and parameters
`L = ceil(log₂ m)`, `n = 2^L`, and `a = 48L`.

The target deterministic policy replaces the original inventory in the
first `m` periods, then runs harmonic feedback. Its expected mean distance
is `O(log m / m)` for `T ≥ m²`, and its expected empirical RMS has the same
bound for `T ≥ m³`, from arbitrary initial supply positions.

Use the manuscript's actual implementation: half-open cells with
right-hand boundary assignment, strict cumulative-mass descent, cached
counts, and selection of the leaf list's head. The null demand endpoint
`1` may be totalized through selection coordinate `0`. Reflection may be
used in proofs; the public process must directly run the specified policy.

Include formal operation and memory results for that same implementation:
`(180 / log 2) log m` charged operations in each period, including initial
replacement, and linear peak memory (`69m` main phase, `54m` replacement;
persistent storage `15m`). Count operations and represented storage in the
explicit real-RAM/pointer model, and connect the charged transition to the
physical stochastic process.

Include the balanced-inventory corollary: a single initial spatial law
gives the stated second-moment bound at every positive horizon; equal
counts in the manuscript's cells suffice when `n` divides `m`, including
deterministic supplies on boundaries.

The existing `../FD1D` development supplies reusable infrastructure.
Its older V5 policy and constants are not the policy being formalized.
The lower bound cited from Kanoria remains a separate external result,
neither silently assumed nor introduced as an axiom.

Completion requires:

- public theorem statements for the concrete implementation;
- the full build and `--trust=0` dependency audit with standard axioms only;
- source hashes and reproducible verification logs;
- an updated statement comparison documenting the exact policy and scope.

Completed November 20, 2026. The final implementation passes the full build,
standard-axiom audit, and proof-marker scan; 91 source hashes and logs are
saved by `python3 verify.py`. A fresh empty-context readback and manuscript
comparison confirm the statements under the documented real-RAM model.
Its bookkeeping findings were corrected before final verification.
The earlier independent readback remains preserved as historical evidence.
