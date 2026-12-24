# Beal manuscript audit · 18 December 2026

[December 14 manuscript](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf).
Notation and page numbers below refer to this edition. This audit concerns Theorem 1.1.
It does not certify the distinct Lean proof.

## Conditional refinement of Theorem 1.2, last clause

Let a primitive zero sum of three nonzero 3-full rational integers have a
designated pair 4-full away from 3. Let T be the remaining term, M the largest
absolute value, H = log M and a = |T|/M. Under the local and global estimates
used in §§7.1–7.3, H < 39.294, hence M < 2^56.69. This is a numerical
refinement of an intermediate estimate, not a novelty claim. Corollary 7.3
later excludes the entire class using further computation.

If a ≤ 1/2, T is smallest since the magnitudes are a, 1−a, 1 after scaling.
Use D with B largest. Neither measured term contributes to σ; the even term
is either T (saving ≥ 4/13) or of order ≥ 4 (saving ≥ .3065 by Lemma 6.1).
Keep the root test 1.87 from Lemma 7.2 instead of rounding log(1.87)/2 to .313.
Then (7.1) gives

    (.17311−1/6) H < log(1.87)/2 + (1/4+7/78)log 3
                      −.256040 − (.3065−.05112)log 2.

Thus H < 39.291. For a > 1/2, use X measuring T. In (7.2), Σ = σ(T)
and σ(T) ≤ H+log a. No other term has order three at two. Retain the
unrounded upper bound C = (1/4+5/36)log 3 − .31891 + (log 2)/6.
At a=1 there is no logarithmic penalty; otherwise the smaller .3652 bound
in Lemma 7.2 applies. Therefore

    (.10009−1/12) H < C + max(.368, .3652 + .10009 log 2).

This gives H < 39.294. Both comparisons use outward rational enclosures:
run python3 audit_beal_bounds.py from this directory.

