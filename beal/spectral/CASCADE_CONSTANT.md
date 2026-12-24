# Optimality of the uniform constant within the cascade estimate

18 December 2026. Source: OpenAI, [Absolute spectral height inequalities
on the projective line](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf),
Theorem 5.1, equations (5.3)–(5.4), pp.40 and 70–71.

The paper minimizes the coefficient in its particular rounding argument
(5.30). The following converse allows every M and Z in (5.4). It is
a statement about that numerical expression, not about the best possible
archimedean inequality. No novelty claim.

Let n=N−1≥0 be integral, y≥1, h=floor(n/M), and define

    D(n,y) = inf M Z² exp((y²+h(√(2Z²+h²)+h))/Z² − 1),

where M ranges over positive integers and Z over positive reals. This
is the exponential of (5.4). Put

    C = sqrt((11+3√17)/2) exp((√17−3)/4).

**Claim.** For every n,y,

    C n y / (1+C/y) ≤ D(n,y) ≤ y²+C n y.

In particular D(n,y)/(ny) tends to C whenever y and n/y both tend
to infinity. No smaller uniform coefficient in y²+C n y can work
for this infimum. For example take y=t and n=t² for positive integers t.

**Lower bound.** Each candidate value D' satisfies D'≥M y² by
exp(v−1)≥v for v=y²/Z². For h>0 set z=Z²/y² and a=Z/(√2 h).
Then exactly

    D'/(M h y) = [√(2z) exp(1/z−1)] [a exp((√(1+4a²)+1)/(2a²))].

The first factor is minimized at z=2 by logarithmic differentiation.
Writing w=√(1+4a²)>1, the log of the second factor is
½ log(w²−1)−log 2+2/(w−1). Its derivative has the sign of
w²−3w−2, so the unique minimum occurs at w=(3+√17)/2.
The product of the minima is C. Consequently D'≥C M h y,
also true when h=0. Now M h≥n−M and M≤D'/y² imply

    D' ≥ C(n−M)y ≥ C n y − C D'/y.

Rearrange and take the infimum. This argument includes unbounded M
and does not exchange the infimum with a limit.

**Upper bound.** For completeness choose a²=(11+3√17)/8, a>0,
M=max(1,ceil(a n/y)), b=n/M and Z²=y²+a b y. Then h≤b≤y/a,
Z²≤2y², and the exponent in D' is at most λθ, with
λ=2a b y/Z² in [0,1] and θ=(√17−3)/4. Indeed replace h by b
and bound √(2Z²+b²) by y√(4+a^(−2)). Convexity gives
exp(λθ)≤1−λ+λ exp θ. Hence

    D' ≤ M y² − a n y + 2a exp(θ) n y ≤ y²+C n y,

as in (5.30). The upper and lower bounds give the asserted limit.

**Implication.** To improve this uniform coefficient for the underlying
window cost, a proof must exploit information beyond optimizing the
two parameters of (5.4), for instance a sharper spacing estimate or
a smaller loss between sublists. The result says nothing about equality
in earlier inequalities or attainability by actual signals.
