# A smaller uniform coefficient for conjugate windows

Research draft, 18 December 2026. Reference: OpenAI, [Absolute spectral
height inequalities on the projective line](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf),
Theorem 5.1, Lemma 5.13 and pp.68–71. We use the cascade comparison
through (5.24), the pivot estimates on pp.68–69 and the sublist argument
on p.70 as inputs. This is a refinement of an upper bound. It gives
no evidence of a false statement in the paper.

**Claim.** In (5.3) one may replace C* ≈ 4.526345 by 4.486, leaving
all other hypotheses and terms unchanged. This requires modifying the
spacing estimate before (5.4). See CASCADE_CONSTANT.md for why tuning
the two parameters in (5.4) alone cannot suffice.

## Retaining the total spacing

Take a signed sublist of k intervals of total width r>0 and h=k−1.
Choose any real b≥h and Z>0. Put

    δ = r/√(2Z²+b²),    T=bδ.

Use the paper's Brouwer fixed point d_i B_i=δ with

    B_i=Σ_j d_j/(|x_i−x_j|+D_ij),

where x_i are the internal endpoints after closing original gaps, and
D_ij sums all spacings between i and j inclusive. Write S=Σ_i d_i,
with S=0 when h=0. The diagonal is 1, hence d_i≤δ and S≤T.
Every denominator is at most r+S. Keeping the off-diagonal terms gives

    T ≥ hδ ≥ S+(S²−Σ_i d_i²)/(r+S) ≥ S+S(S−δ)/(r+S).

In particular for b≥1,

    T−S ≥ T(T−δ)/(r+3T).                                  (A)

Indeed (T−S)(r+S)≥S(S−δ), and adding
(T−S)(T+S−δ) gives (T−S)(r+T+2S−δ)≥T(T−δ).

Let E be the loss P₀−P(L,U)+Tr(G)/(2Z²) in (5.24). The pivot bound
on p.69 is F_i≤(r+S)² exp(1−B_i)/(4d_i) for i<k and F_k≤r.
Since B_i exp(1−B_i)≤1, (5.26) and the bound hδ/2 on the
logarithmic loss give

    2Z² E/r ≤ 1 + bδ Z²/r + b(r+S)²/(2δr)
            ≤ 1 + b(√(2Z²+b²)+b) − b(T−S)/δ.

The second line uses (r+T)²−(r+S)²≥2r(T−S). Thus with τ=T/r
one may subtract the following uniform quantity from the numerator
of the spacing estimate with b in place of h,

    L = b(b−1)τ/(1+3τ) if b≥1, and L=0 otherwise.           (B)

This holds even for a one-piece sublist, where 2Z² E/r=1. For
every sublist use its own width r. The ratio τ=b/√(2Z²+b²) is common.

## Uniform choice and rounding

Write n=N−1, y=√(1+Y²). If n=0 use (5.4) with M=1,Z=y.
If y≤4.486 use (5.4) with M=N,Z=y, since Ny²≤y²+4.486ny.
Otherwise put

    a=17/10,   M=ceil(an/y),   b=n/M,   t=b/y,
    Z²=y²+aby,   λ=2aby/Z².

Here 0<t≤1/a, 0<λ≤1 and h≤floor(b) in every sublist.
Use (B) before adding the sublist estimates. The common logarithmic
loss between sublists is bounded as on p.70 by r log(M)/2.
Summing the width-weighted estimates and averaging the variances
as there gives the logarithm of M Z² exp(F) in place of the logarithm
in (5.3), where

    F = (y²+b(√(2Z²+b²)+b)−L)/Z²−1,
    F/λ = [√(2+2at+t²)+t−a]/(2a) − L/(2aby).

The first term increases in t. For t≤1/2 it is <0.24 by substitution.
For t>1/2 it is <0.287 by substituting 1/a. In this second case b>2,
and τ=t/√(2+2at+t²)>6/25 by monotonicity and evaluation at 1/2.
Consequently

    L/(2aby) = (1−1/b)t τ / (2a(1+3τ))
             > (1/2)(1/2)(6/25)/(2a(1+18/25)) > 0.01.

Thus F≤0.277 λ in both cases. By the chord inequality for exp,

    M Z² exp(F) ≤ M y² − a·n·y + 2a exp(0.277) n y
                ≤ y² + 4.486 n y.

We used M≤1+an/y and
2a exp(0.277)<4.486. For an elementary rational certificate, bound
exp(x) by 1+x+x²/2+x³/6+x⁴/(24(1−x/5)) at x=277/1000.
This completes the claimed change in (5.3) conditional on the stated
inputs. It does not change the fixed-N leading term as y tends to infinity.

## Verification scope

The reviewed PDF has SHA-256
`ceb103a5340739235684658f612f1eeebae88ffa1ba492c72710cf0fd58598b1`.
A separate model review checked (A), (B), sublist aggregation and
rounding against pp.68–70. Lean checked the conditional calculation in MathProofs/CascadeSpacing.lean
(corrected_loss_of_fixed_point and normalized_correction_lower_bound).
The conditional proof covers aggregation, averaging,
ceiling choice and the final logarithm. See CascadeAggregate.coefficient4486
and CascadeRounding.uniform_choice. Its inputs are the original singleton
bound and the data of (5.24) with weighted variances, cross-kernel comparison,
fixed points and pivot estimates. See README.md.
The analytic construction of those inputs remains external.
No human referee review is claimed. For exact rational endpoint checks run
`python3 audit_cascade_rationals.py`.
The application on p.151 concerns the finite cost A∞. The refinement
does not settle the underlying product formula or change the stated
Beal conclusion.
