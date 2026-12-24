## A direct unstable-case bound for the Beal profiles

This specialization of [31, Lemma 3.2, pp.17–18] bypasses its Theorem
3.3 and the auxiliary stable coordinate-line comparison (3.10) for these
two profiles. It is not a claim of priority or a replacement for the
stable spectral inequality.

**Claim.** With a constant nonrational mark P and the flags of Beal p.13,
write R=∫a dz/z², B=∫a dz/z and C₀=Σ C⁰_p. In the unstable case,

    Σ_v n_v g_v log p ≤ h(P) + C₀/R − B/2.

Indeed each conjugate has mass at most R/2, so a strict majority line
α is rational and consists entirely of flags. Let W₁ be its flag mass
and W₂ the rest, in units w_v=w log p. Then W₁>R+W₂. At α-places use
the negatively shifted column. A primitive mark has nonzero coefficient
on this column of valuation c_v=log(||x||_v/|det(α,x)|_v), since the
flag basis is unimodular. Elsewhere choose a column with unit coefficient
and upper-bound its shift by the positive shift.

To meet previous kernel constraints multiply that column by one ξ_t for
each prior layer at slot t. In the current slot s, division by ξ_s^j
removes its own j prior factors exactly; the other factors have nonzero
evaluation. This produces a test output, hence an upper bound on the
minimum valuation. Every unordered pair of layers in distinct slots
contributes its contact once. Integrating the shifts against dz/z² gives
±w_v B/2. The argument extends by pivot continuity. Consequently

    Σ n_v D⁰_v ≤ R Σ n_v c_v + C₀ − (W₁−W₂) B/2.

Here the sum of c_v was enlarged to all places by nonnegativity. The
product formula and determinant-one metric give Σ n_v c_v ≤ h(P)+h(α).
The charge Σ n_v w_v h(α_v) ≥ W₁ h(α) ≥ R h(α) since all positively
weighted flags have positive height. Subtract and divide by R using
Beal (4.2). This argument uses the full scalar contact because it starts
with D⁰, not the already corrected G. It also works at equality W₁=R+W₂.

For D, B=log 10 and C₀=(13/20)log 2+(4/15)log 3; for X, B=log 16
and C₀=log 2+(1/3)log 3. audit_profiles.py gives upper bounds
−.57936258 and −.68006017 respectively. These suffice for the weakened
comparison with f_D and f_X used in (4.6); no assertion about the exact
reflection term is needed. In the stable case [31, Theorem 2.1] gives
(4.3) directly. Thus only its stable, constant-mark, positive-reflection
version remains necessary on this route.

**Cross-check of the published route.** In [31, (3.7)] the majority flag
has Bα=0 and W₁−W₂=R+ε. For the coordinate test in (3.10), the two
lines both have mass R and height zero. The negative column gives
G=C₀/2−RB/2 exactly by scalar elimination. Applying 2.1 gives
C₀−RB≤Areal≤A_P, since equal marks minimize the cross term and negative
reflection minimizes the reflection term. Substitution leaves −εB/2
as in (3.9); the positive flag charges above already suffice for (3.8)
here. No dependence on optimal metric duality or Proposition 3.4.

### Alternative proof of persistence by a determinant

Let x,y be shortest rows on consecutive bad bands s,ρs. If independent,
their determinant has archimedean mean log modulus at most
log 2−(1+ρ)(D+ε/2)s. At any weighted place the mixed terms in the
common flag basis have log bounds sw_v/2−ρ²sw_v/2 and
−ρsw_v/2+ρsw_v/2; the determinant thus has no positive contribution.
At a resonance shared in the same piece the two pole directions agree,
so the determinant has pole order at most a, not 2a, by alternation.
Count all first-band poles by (8.5), for a cost 2Ds+O(δs)+o(s).
Any new second-band resonance in [l,b] satisfies
s/l < p ≤ ρs/l: its upper endpoint already implies p≥ρ²s/b.
Their total additional log cost is O(δs)+o(s) by the prime count
on this finite list, even charging the maximal order. Elsewhere both
rows are integral. The total is strictly negative for small δ and large
s, contradicting the product formula. Thus the shortest line persists.
This bypasses the integer multiplier in the paper; the original exit
interval [ρs/b,ρ²s/b] also gives the claimed bound.

### Why equality suffices

Only the lower half of (8.8) is needed for the bounded-gap conclusion.
Normalize a spanning row z of the persistent line U to have one entry 1.
For any tz in the lattice, at each finite place the last nonzero
coefficient c_v(z) imposes log|t|_v ≤ A_v−log|c_v(z)|_v, with A_v
as on p.149. The finitely many nonzero coefficient forms contribute
at most O(1+h_max(U)) in absolute weighted log sum by the product
formula applied to each form. Therefore, directly by the product
formula for t and the entry 1,

    log ||tz||∞ ≥ −Σ n_v A_v − O(1+h_max(U))
                 ≥ −Ds − O(δs) − o(s) − O(1+h_max(U)).

The last inequality uses M(σ⁻¹U)≤W/2+D, allowing equality. This avoids
a second minima argument for the line ideal. At the start s₀ of a run,
the finite pole and flag budgets plus the shortest row's archimedean
bound give h_max(U)≤C s₀ with C independent of the run. At the end
s₁ absorb the uniform asymptotic errors into εs₁/4. Badness then implies
s₁/s₀≤4C'/ε. Thus the number of consecutive bad bands is at most
1+log(max(1,4C'/ε))/δ after the initial cutoff. The strict margin
comes from the tolerance in badness, not from strict stability.
This supplies the bounded-gap input to 8.8; no claim of novelty.

