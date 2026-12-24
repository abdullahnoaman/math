# Uniform powers and a smaller seven-full search

Abdullah Noaman · AI-assisted Lean research · 24 December 2026

Use this four-file patch alone against [openai/math at 25d68c0](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean). The new base-sum estimate is 6359³. OpenAI uses a descent cutoff of 6954³.

## Mathematical changes

* Pair/Height.lean proves sum_ge_five for arbitrary exponents i ≥ 3 and j,k ≥ 5 under the two degree estimates. The proof orders the powers and then compares fifth powers. No reduction of exponents is assumed.
* bound377 and bothSeven use the existing rational c6 estimate and the degree-six weights for two seven-full terms. The logarithmic height is strictly below 95 log 2. The caller formerly used bound375 after weakening one hypothesis, giving separate 102-bit ceilings.
* bound375_direct removes a disjunction at the mixed branch. The two orientations still need distinct rectangles.
* Pair.lean, Pair/Ranges.lean and Pair/Rectangles.lean use prime caps 97 and 101 in place of 103, and the seven-full square now has 95-bit sides. The sieve code is unchanged. Its kernel verification must be rerun because the proposition changed.

See Sections 3 and 4 of the accompanying paper. The counting script uses the exponent filter in Ranges.lean, including the cap, and counts positive inputs before pruning. The reduction of 74.61% is not a measured speedup. The degree-six and rational estimates, the separate fifth-power descent, and the finite sieve remain dependencies.

## Reproduce

With Python 3.9+, Git and elan, from this directory run

    python3 count.py
    python3 verify.py /tmp/beal-extended-review

Choose a destination that does not yet exist. The script checks source hashes, builds the pinned Lean 4.34.1 project in isolation and checks ten declarations. Use --prepare-only for the source checks alone. The manifest fixes Mathlib. The included LICENSE applies to the upstream code. The changes are proposed for review.
## Recorded verification

A clean Lean 4.34.1 build compiled all 924 OpenAI modules required by Beal.Main, with cached external dependencies. All 924 source digests matched. Nine local declarations and the final theorem reported only propext, Classical.choice and Quot.sound. See clean/ for logs. The top-level integration logs document a separate incremental check.
