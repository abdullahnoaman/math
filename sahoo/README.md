# Sahoo 163/197 application audit

[Read the paper](paper/Sahoo.pdf) · [LaTeX source](paper/Sahoo.tex)

This public package contains a reproducible finite GF(2) certificate and source
notes for a bounded audit of S. Sahoo, [arXiv:2509.21083v1](https://arxiv.org/abs/2509.21083), Corollary 1.12.

The exact circular-unit sign matrices have ranks 79/81 (conductor 163) and
95/98 (conductor 197), with explicit nonzero kernel witnesses. Thus the
circular-unit calculation does not establish all real signatures at either
conductor. Under the standard external circular-unit index and narrow-signature
theorems documented in `source-notes.md`, this makes the odd narrow-class-number
hypothesis used by Propositions 1.9–1.10 unavailable for these two entries.
This is a hypothesis/application correction, not a disproof of Sahoo’s
conclusions, an accepted erratum, or a Beal proof.

The class-number background is not being claimed as new: Dummit, Proposition 2
(Nagoya Math. J. 238 (2020)), records the conductor-163 circular-signature rank
and proves that the ordinary and narrow class numbers are equal and divisible by
four. The present certificate supplies the finite rank/witness check at 163 and
197 and makes no priority or novelty claim.

The sine quotients are the standard real circular generators after the Galois
substitution `zeta -> zeta^2`, up to signs. Washington, *Introduction to
Cyclotomic Fields*, 2nd ed., §8 supplies the circular-unit basis/index and
narrow-signature bridge; these algebraic facts are external to the Lean files.

The algebraic bridge is not formalized here. The Lean files are finite-sign
certificates only; Washington’s circular-unit and class-number results remain
external inputs. No independent expert review, author/journal response, or
submission is claimed; no priority or novelty claim is made.

Finally, Sahoo’s equation `a^(2p) + b^(2q) = c^r` has an independent route to
the same Diophantine conclusion in the accompanying research release: after
absolute values, the three positive bases have exponents at least three, so the
Beal theorem forces a common prime divisor, contradicting primitivity. This does
not repair the original parity computation or its hypothesis application.

## Reproduce

From this directory run:

```sh
python3 verify_f2.py
```

The verifier uses integer modular arithmetic and exact GF(2) elimination; it
does not use floating point, PARI, or a local/private path. `verify_f2.log`
records the expected ranks and witnesses. `note.md` and `source-notes.md` give
the predicate, hypotheses, provenance, and review checklist. `lean_sources/`
contains the existing finite Lean sources, unchanged in this release copy.

## Supplementary cross-check

Run gp -q relative_exact.gp using PARI/GP. The columns are the prime, relative class number, its 2-adic valuation, the inertness indicator and the indicator for r not congruent to 1 modulo 8. This separate calculation is not the narrow class number. To inspect the Lean certificates use a Mathlib project with Lean 4.37.0-rc1 and put both sources under MathProofs/ before building MathProofs.SahooSign and MathProofs.Sahoo197. The Python certificate is standalone.

Run `python3 check_all.py` to reproduce `check_all.log`. Independent column elimination gives full circular signature rank for 27 of the 29 listed conductors. Only 163 and 197 are deficient. The order of 2 modulo sign is maximal at both. This scan does not audit the remaining hypotheses.
