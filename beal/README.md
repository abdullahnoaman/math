# Height bounds for primitive sums of powerful integers

[Read the paper](paper/Beal.pdf) · [LaTeX source](paper/Beal.tex)

Abdullah Noaman · AI-assisted research · 24 December 2026

OpenAI’s [formal proof of Beal’s conjecture](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) uses height bounds to limit a finite search. This submission sharpens those bounds while preserving the final theorem.

* Sections 1–4 of the paper correspond to [the four-file Lean change](extended/README.md). The seven-full search uses 95 bits in place of 102. Run python3 count.py and python3 verify.py /tmp/beal-review in extended/ with a new destination.
* Section 5 uses [rational enclosures](manuscript/HEIGHT_BOUND.md). Run python3 audit_beal_bounds.py in manuscript/.
* Section 6 separates [optimality for equation (5.4)](spectral/CASCADE_CONSTANT.md) from [the proposed 4.486 coefficient](spectral/CASCADE_SPACING.md). The latter uses a modified estimate. See [the concrete digit proof](witt/README.md) for the separate four-digit minimum.
* Section 7 concerns [the finite-depth quotient](witt/REVIEW.md). The paper’s normalized length facts enter explicitly.

Use the separate toolchains and replay scripts in spectral/ and witt/. These standalone projects do not enter the main Lean change. The verification records describe local checks.
