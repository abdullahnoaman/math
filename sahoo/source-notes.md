# Source and provenance notes

## Primary sources checked

* S. Sahoo, arXiv:2509.21083v1, especially Propositions 1.9--1.10 and Corollary
  1.12: <https://arxiv.org/abs/2509.21083> and the HTML source at
  <https://arxiv.org/html/2509.21083v1>.  The local audit records that the two
  primes remain listed in the corollary while the propositions require the
  narrow-class-number parity hypothesis.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., §8 (Lemma 8.1
  and Theorem 8.2), DOI landing page:
  <https://link.springer.com/book/10.1007/978-1-4612-1934-7>.  These are the
  external inputs identifying the circular-unit generators modulo squares and
  their index in the real-field unit group.  The corrected second-edition DOI was checked against Springer on 2026-12-08.
  The chapter text/theorem numbering is inherited from the existing research note,
  not independently re-read during this packaging pass. It is not locally formalized.
* Dummit, “A note on the equivalence of the parity of class numbers and the
  signature ranks of units in cyclotomic fields,” Nagoya Math. J. 238 (2020),
  <https://www.cambridge.org/core/journals/nagoya-mathematical-journal/article/note-on-the-equivalence-of-the-parity-of-class-numbers-and-the-signature-ranks-of-units-in-cyclotomic-fields/DFAAD1914CA2C856EA78ECBE4E2E2BC9>.  This is a contextual cross-check, not needed by the Python certificate. Proposition 2 records the rank 79/81 at conductor 163 and proves equality of ordinary and narrow class numbers, both divisible by four; it does not give an exact value four.

A bounded search of the arXiv record and general journal/author search did not locate
an Sahoo correction or erratum.  Journal/author status was not independently confirmed;
there has been no contact with the author or editor.

## Mathematical dependency boundary

Let `E` be the units of `K=Q(zeta_r)^+`, `C` the circular units, and `n=(r-1)/2`.
The Python program proves that the sign vectors of the standard rows have a deficient
rank and supplies a nonzero relation.  To infer even narrow class number one still
uses the standard external facts: the listed circular units give the relevant basis
modulo squares; `[E:C]` is the ordinary class number; and
`h_narrow = h · 2^(n-rank(sign(E)))`.  If `h` is odd, the odd-index inclusion makes
`C -> E/E^2` surjective, so the deficient circular rank forces deficient unit rank;
if `h` is even, narrow parity is already even.  This is an application of external
theorems, not a locally Lean-proved class-number theorem.

The notation `h^+` is convention-dependent in the literature.  This bundle always
says “ordinary class number” or “narrow class number” explicitly and does not infer
one from a relative CM class number.  The old PARI/GP log's `h^-` values are retained
only as a cross-check and are not used by the exact verifier.

## Provenance table

| Item | Status |
|---|---|
| Matrix construction, ranks, and witnesses | New minimal Python packaging; exact local computation |
| Sahoo statement and hypotheses | Source transcription from arXiv v1; not independently accepted |
| Circular-unit basis/index and narrow-class formula | Established external inputs, not locally formalized |
| 163 Lean sign certificate | Existing `MathProofs/SahooSign.lean`; not edited here |
| 197 Lean sign certificate | Existing `MathProofs/Sahoo197.lean`; successful final source check recorded; earlier failed run superseded |
| Independent external review | Not achieved |
| Beal consequence | None; this note identifies two unsupported hypothesis applications only |


Packaging review corrected stale worker claims of a current197 Lean compile error:
final-sahoo197-source.json records exit 0, and the later integrated audit passed 98
declarations. It also corrected a first-edition DOI mistakenly labeled second edition.
Independent expert review remains outstanding; neither automated review nor citation
metadata alone establishes novelty or external acceptance.
