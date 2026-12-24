# A bounded correction to the `r=163,197` applications in Sahoo Corollary 1.12

*By Abdullah Noaman. No priority or novelty claim is made.*

## Summary

The exact sign matrices attached to the standard real circular units have ranks
79 of 81 at conductor 163 and 95 of 98 at conductor 197.  Each has an explicit
nonzero kernel witness.  Thus the circular-unit signature calculation does not
provide all real signatures at either prime.  Under the standard Washington
circular-unit index and narrow-signature formulas, this means the narrow class
number is even at both primes.  Consequently Sahoo's Propositions 1.9--1.10,
which require odd narrow class number, do not justify these two entries of Corollary 1.12. The Diophantine conclusions nevertheless follow independently from the Beal bridge described below.

This is a precise hypothesis-application correction, not a disproof of the
corollary's conclusions and not an unconditional Beal result.

The relevant class-number conclusion is already present in Dummit, Proposition
2: at conductor 163 the circular-signature rank is 79 of 81, and the ordinary
and narrow class numbers are equal and divisible by four. Exact equality to four
is not asserted here. The full unit group can realize every signature even when
the circular units cannot.

## Exact certificate

For `n=(r-1)/2`, use rows indexed by `-1, eta_2, ..., eta_n` and columns
`k=1,...,n`.  The entry for `eta_a` is

\[
  M_{a,k}=1 \quad\Longleftrightarrow\quad (ak\bmod r)>n.
\]

This is the sign of the sine quotient at the `k`th real place, using the elementary
sign rule for `sin(2 pi m/r)`; the Python verifier itself uses only this integer
predicate.  It reports:

| conductor | `n` | rank over `F_2` | deficiency | witness row indices |
|---:|---:|---:|---:|---|
| 163 | 81 | 79 | 2 | the 53 indices printed in `verify_f2.log` |
| 197 | 98 | 95 | 3 | the 55 indices printed in `verify_f2.log` |

For each row-index set `S`, XOR of the corresponding rows is exactly zero and `S`
is nonempty.  The witness therefore proves a nontrivial kernel relation; it is not
merely a rank estimate.  The full lists are deliberately emitted by the script and
log rather than abbreviated in this note.

## Why this reaches the narrow class number

The last implication is not a Python or Lean theorem here.  It uses the external
cyclotomic-unit results cited in `source-notes.md`: the indicated circular units
form the standard basis modulo squares, their index in the real unit group is the
ordinary class number, and the narrow class number is obtained from the unit-sign
rank by the usual power of two.  If the ordinary class number is even, the narrow
class number is even.  If it is odd, the odd index forces the circular units to
surject onto `E/E^2`; the deficient circular signature rank then makes the unit
signature rank deficient, again forcing an even narrow class number.

This wording avoids the common ambiguity in `h^+`: the claim concerns the narrow
class number explicitly, while the ordinary class number and the CM relative class
number are separate quantities.

The sine quotients match Washington's usual real circular generators after the
Galois substitution `zeta -> zeta^2`, up to signs. This is the bridge between the
displayed matrix and the cited circular-unit theorems.

The correction is also separate from the Diophantine conclusion. For
`a^(2p)+b^(2q)=c^r`, nontriviality and odd `r` allow positive absolute-value
bases with exponents at least three. OpenAI’s Beal theorem then forces a
common prime divisor, contradicting primitivity. Thus the conclusion can be
obtained independently even though the original odd narrow-class-number route
fails.

## Review status and limits

The arXiv v1 statement, bibliographic Washington references, and a Dummit
parity/signature paper were checked in bounded source passes. The Washington chapter
text was not independently inspected in this packaging pass. No author or journal erratum was found in
that pass, but journal status was not independently established. No qualified
external reviewer has validated this bundle, and no external submission, contact,
priority, or novelty claim was made.
The existing 163/197 Lean files are provenance artifacts; both have recorded successful source checks, but neither file formalizes the algebraic identification with
circular units or Washington's theorems. The exact Python result should therefore
be described as a finite GF(2) certificate, not as a fully formalized class-number
proof.


## Explicit generators and hypotheses for expert review
Let zeta=exp(2*pi*i/r) and eta_a=(zeta^a-zeta^(-a))/(zeta-zeta^(-1)).
These are real cyclotomic units; their values under zeta -> zeta^k equal
sin(2*pi*a*k/r)/sin(2*pi*k/r). For 1<=k<=(r-1)/2 the denominator is positive.
The standard circular-unit generating set is transported to these eta_a by the
Galois substitution zeta -> zeta². An expert should check that normalization and
the cited basis/index facts in precisely this convention. No claim concerning
ordinary class numbers of the other 27 listed primes is needed for this note.

Run `python3 check_all.py` to reproduce `check_all.log`. Independent column elimination gives full circular signature rank for 27 of the 29 listed conductors. Only 163 and 197 are deficient. The order of 2 modulo sign is maximal at both. This scan does not audit the remaining hypotheses.
