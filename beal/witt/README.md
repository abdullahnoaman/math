For the finite-depth quotient proof start with [REVIEW.md](REVIEW.md). The precision calculation follows.

# Exact prefix precision in the Witt-vector coefficient ring

AI-assisted research by Abdullah Noaman · 23 December 2026

## Result for review

At p = 7 take K = ℚ(ζ₇), all six embeddings into ℂ₇, one slot of order one
per embedding, shift zero and depth d = 4 log 7. In equation (6.30) of
[Absolute spectral height inequalities on the projective line](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf)
(pp. 98–99), the printed sum gives 24. **The exact positive digit count for
the same ideal containment is four.** The decrease is 20 digits, or 83⅓%.
The printed sufficient bound remains valid.

Let S be the arithmetic tensor ring of §6.2, B the common shift-zero
Teichmüller bracket evaluating to 7, and Ξ the product of the six kernel
generators. In S, for every positive integer l,

    7^l ∈ (Ξ, B^4)  if and only if  l ≥ 4.

Indeed, 7 − B vanishes at every branch. Factoring out a kernel generator
preserves vanishing at each remaining branch by separation and cancellation.
Thus Ξ divides 7 − B. Reducing modulo Ξ now gives 7⁴ = B⁴ there. Conversely,
evaluation at one branch sends Ξ to zero and B to 7 in the valuation ring,
so containment forces 7⁴ to divide 7^l in that ring. Passing to the
fraction field for this last division would lose the lower bound.

## What Lean checked

- ConcreteModel.lean defines the model from OpenAI's WittBuild.model and
  Fontaine.prism. The underlying ring is the Witt ring of the pretilt of
  the integers of ℂₚ tensored over ℤ with the integers of K. Weights.lean
  proves the required comparisons for its Teichmüller brackets.
- ConcreteDigits.lean proves the grouped bound for lists of nonnegative shifts
  and arbitrary natural orders with distinct branches within each group.
  At a single first-order shift it proves the exact rounded threshold for
  every nonzero Teichmüller truncation.
- Components.lean takes the maximum across groups with unit cross-evaluations.
  It derives coprimality by lifting the inverse. Identification of a proposed
  partition with the residue components on p. 74 still requires proving
  that cross-evaluation condition for that partition.
- FieldSeven.lean and Applications.lean instantiate the cyclotomic example
  and prove the general bracket-power equivalence. Comparison.lean computes
  the depth and the original count. Consequences.lean proves both membership
  at four and failure at three, without premises, for the six actual embeddings.
  It also gives the annihilation implication for any module element killed
  by both defining multipliers.
- ConcreteAxis.lean and ConcreteJets.incident in Applications.lean give the
  exact simultaneous lifting criterion for a nonzero integer prefix and
  Teichmüller shift and truncation. This is the algebraic containment
  underlying the first-order stabilization claim.

The result concerns (6.30) and the stated containment criterion. The
analytic probe, colength and capacity arguments of the paper and the full
application of Theorem 6.21 have not been formalized here. The calculation
does not imply a sixfold runtime gain or alter the conclusion of Beal.
Independent mathematical review and priority assessment remain open.

## Reproduction

Use elan, Git, Bash and Python 3. From the extracted WittReview directory run

```sh
lake exe cache get
bash replay.sh
```

The first command obtains the external Mathlib cache. The second rebuilds
the local proof tree and checks all twelve printed axiom lists. The bundled
audit.log records the local result. No compiled files are distributed.
Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 are pinned.
The 22 files under OAI/ are unchanged from [openai/math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI)
at commit 25d68c071b4859f800ddbe07a3d51f37830104d2. See LICENSE-OpenAI.
The local build used the existing external Mathlib packages. The package
has a separate Lake configuration from the main Beal proof. No modification
of the OpenAI sources is needed.
