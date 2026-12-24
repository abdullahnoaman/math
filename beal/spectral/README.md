# Two refinements of the spectral height paper

24 December 2026 · AI-assisted mathematical review

[Reviewed source, commit 25d68c0](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)
with SHA-256 `ceb103a5340739235684658f612f1eeebae88ffa1ba492c72710cf0fd58598b1`.

## Proposed additions for author review

**Theorem 5.1, equation (5.3), pp. 40 and 68–71.** The coefficient
4.526345… can be replaced by 4.486 under the same comparison and fixed-point
estimates. Retain the actual sum S of the spacings in the estimate for the
last endpoint on p. 69. Bound the off-diagonal terms before discarding S.
Use this improvement in each sublist before adding the cross-kernel loss.
The optimality analysis for the old expression (5.4) is unaffected.
CASCADE_SPACING.md contains the replacement proof. The coefficient drops
by about 0.89%. Only the coefficient inside the logarithm changes.
The fixed-N leading asymptotic and the conclusion of Beal remain unchanged.

**Equation (6.26), pp. 94–96.** In the scalar order-one case with common
shift d, take the largest incident sum of normalized contacts and the slot's
prefix valuation, then add d. This is the exact stabilization threshold,
including equality. This specialization does not replace the general row
result. A useful review test is a one-slot profile, where the contact sum
vanishes. JetBridge.sharp passes from the valuation grid to real parameters
by propagating zeroes to easier truncations and taking the limit at equality.

**Equation (6.30), pp. 98–99.** Group the slots on each component by
shift. One bracket per shift raised to the maximum order at that shift
suffices. For a common shift at order one, evaluation supplies the matching
lower bound. In the six-slot example with a fourth bracket power, the
sufficient count falls from 24 to the exact positive count 4. This is an
83.33% reduction in the count for this ideal containment. The ambient
computation may have other precision requirements. See STABILIZATION_THRESHOLD.md.

## What the Lean proofs establish

| Declaration | Checked result | Inputs left external |
|---|---|---|
| CascadeAggregate.coefficient4486 | From the fixed-point and pivot data through spacing, entropy, weighted averaging, rounding and the final logarithmic inequality | The singleton bound from (5.4), existence of the data in Window and Data, including the original comparison (5.24), kernel and variance estimates |
| JetBridge.sharp | Exact scalar first-order threshold at real shifts and energies | Principal separated kernels, surjective evaluations, valuation laws, dense brackets, continuity, propagation to easier truncations and zero length iff containment on the grid |
| JetReal.integral_cutoff | Zero integrated deficit iff the per-frequency bound holds almost everywhere on the active set | Nonnegativity, integrability, positive active frequencies and the pointwise criterion |
| JetHigher.scalar_stabilization | A sufficient higher-order bound and simultaneous interpolation | Multiplicative brackets, normalized factors with the stated valuations and divisibility by prefix and off-target powers |
| JetDigits.pow_mem_span_of_digitCount_le | Grouped sufficient digit count on each component | Shared brackets, kernel separation and the two bracket divisibility comparisons |
| JetDigits.six_slots | Exact four-digit criterion for six first-order slots at p = 7 | Valid shift group and a nonzero nonunit 7 in the target domain |

The proofs use the paper's results as explicit hypotheses. Axiom inspection
does not discharge those hypotheses. The concrete Witt-ring model, analytic
window construction, cyclotomic realization and full capacity arguments are
outside this package. These are separate manuscript results. OpenAI's Beal
Lean proof does not import these files.

## Reproduce the checks

With elan, Git and Python 3 installed, run these commands from this directory.

```sh
lake exe cache get
bash replay.sh
python3 audit_cascade_rationals.py
python3 audit_vandermonde_threshold.py
```

The Lean toolchain is 4.37.0-rc1. The manifest pins Mathlib at
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The local replay used existing
external Mathlib packages with a fresh project output directory. See
audit.log and numeric.log. The check allows any subset of propext,
Classical.choice and Quot.sound. The 2,214 Vandermonde tests cover a
discrete valuation analogue only.

## Recommended review questions

1. Can the p. 69 pivots and the cross-kernel comparison be applied to each
   sublist with its own width and a common spacing ratio? Check the
   one-interval case and the switch at b = 1.
2. Do the shared brackets in (6.30) have the exact divisibility properties
   used in JetDigits on every active component? Check the empty component
   and zero depth separately.
3. Does the deficit used in (6.23) propagate to easier truncations for
   real shifts as it does on the dense grid? One may alternatively use the
   quantitative cyclic-axis estimate in JetReal.real_cutoff.

No false statement has been established in these sections. The recommended
classification is a proposed sharpening and a specialized corollary. A
correction would require an explicit failure of a stated claim under its
own hypotheses. Independent review and priority assessment remain open.
