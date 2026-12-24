# Reviewing the quotient calculation

Scope is equation (6.23) of [Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf), pp. 94–95. Take one scalar input, distinct first-order slots, a multiplier m nonzero at those slots, and a nonzero Teichmüller truncation t. For the paper take m = P T_d and t = T_x. Depths here are represented by brackets.

## What to inspect

1. In ActiveTarget.lean, denominator_iff identifies the subgroup on the active coordinates with all vectors ev(m f) + ev(t) z. The map targetEquiv identifies the quotient by the all-slot relations with this finite-target quotient. Its lift commutes with the diagonal scalar action by restrict_act. Coordinates outside the list impose no relations on the active coordinates.
2. In QuotientBridge.lean, CyclicStep asks for actual induced quotient homomorphisms with scalar-compatible lifts. Inspect quotient_step for the short exact sequence. The left map sets the pivot coordinate to zero. A class in the kernel of the projection has a representative y with yᵢ divisible by b. Subtract a relation z with zᵢ = yᵢ. Then y − z is a preimage under the left map.
3. In PivotSlice.lean, slice identifies the new denominator after that subtraction. In QuotientBridge.lean, certified iterates the step to construct a finite filtration of the quotient with cyclic factors O_Cp/(b). The terminal quotient is zero. No assumption about length is required to construct it.
4. In quotient_all_depths the same greedy ordering gives that certificate, the filtrationLength calculation, and the value of every NormalizedLength on the presentation. The total is the sum of the clipped pivots. The proof works for the concrete Witt model. The length function is evaluated on relation subgroups, so lam U denotes the length of the presented quotient V/U.

## External input and exact limit

NormalizedLength is an explicit hypothesis. It requires zero on the zero quotient and additivity for a scalar-compatible short exact sequence whose right quotient is O_Cp/(b) at slot i and whose left term already has a finite cyclic filtration. Its increment is the normalized valuation p^(−sᵢ)ν(b). This hypothesis mentions neither pivot choice nor the desired formula.

To apply the result to the paper, restrict scalars from the evaluation ring to A. The stable subgroups and compatible maps preserve this action. Each nonzero-b cyclic quotient is a finitely presented torsion module with the slot action, hence has the stated length by (6.5). A finite extension of such modules is finitely presented and killed by common sufficiently large powers of p and brackets (multiply annihilators along the filtration). Lemma 6.2 then supplies additivity. Thus the paper's λ satisfies the law on these presentations. Its values outside that domain may be assigned arbitrarily.

This last application of Lemma 6.2 and (6.5) is external. The files do not construct the paper's general Witt-module length, prove its independence of p-killed filtrations, or formalize the real-depth continuity argument. The axiom audit checks for undeclared assumptions in the Lean proofs. It does not discharge explicit hypotheses.

## Reproduce

From the extracted WittReview directory with elan, Git and Python 3 available, run

    shasum -a 256 -c SHA256SUMS
    bash replay_colength.sh

Use the pinned toolchain and manifest. On a new machine Mathlib's cache can be fetched with `lake exe cache get`. The replay builds the local imports, prints the axioms of the audited declarations, checks them against the standard whitelist, and runs the finite analogues. The previous precision project has a separate replay.sh. This is a standalone local extension and does not rebuild the full Beal proof.
