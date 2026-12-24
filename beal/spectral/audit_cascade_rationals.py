"""Exact Fraction audit of the numerical bounds in CASCADE_SPACING.md."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("assertions required")

def sqrt_lt(rad, bound):
    """Certify sqrt(rad) < bound, with rad,bound positive rationals."""
    assert rad >= 0 and bound > 0
    return rad < bound * bound

def sqrt_gt(rad, bound):
    """Certify sqrt(rad) > bound, with bound nonnegative rational."""
    assert rad >= 0 and bound >= 0
    return rad > bound * bound

checks = 0
def check(condition):
    global checks
    assert condition
    checks += 1

a = Q(17, 10)

# Endpoint bounds for g are checked by squaring the equivalent inequalities.
def g_lt(t, c):
    # sqrt(rad) < a - t + 2*a*c; RHS is positive in both uses below.
    rhs = a - t + 2*a*c
    return sqrt_lt(2 + 2*a*t + t*t, rhs)

check(g_lt(Q(1, 2), Q(24, 100)))
check(g_lt(1/a, Q(287, 1000)))

# tau(1/2)>6/25; tau is increasing, as used in the text.
tau_t = Q(1, 2) / Q(1, 1)  # numerator t; compare after clearing radicals
tau_rad = 2 + 2*a*tau_t + tau_t*tau_t
check(sqrt_lt(tau_rad, tau_t * Q(25, 6)))

# In the t>1/2 branch, b>2 and the L-term exceeds .01.
# The displayed product is a rational lower bound after b>2 and tau>6/25.
lower_L = Q(1, 2)*Q(1, 2)*Q(6, 25) / (2*a*(1 + 3*Q(6, 25)))
check(lower_L > Q(1, 100))
check(Q(1, 2) < Q(1, 1)/a)  # nonempty second branch endpoint

# The exp chord coefficient uses the stated Taylor/geometric remainder.
x = Q(277, 1000)
exp_upper = 1 + x + x*x/2 + x**3/6 + x**4/(24*(1 - x/5))
check(exp_upper > 0)
check(2*a*exp_upper < Q(4486, 1000))

# C*=sqrt((11+3*sqrt(17))/2)*exp((sqrt(17)-3)/4)>4.486 by rational
# lower bounds (all radical comparisons are positive squarings).
check(sqrt_gt(Q(17), Q(412, 100)))
check(sqrt_gt((11 + 3*Q(412, 100))/2, Q(341, 100)))
exp_lower = 1 + Q(28, 100) + Q(28, 100)**2/2
check(exp_lower * Q(341, 100) > Q(4486, 1000))

# The two elementary branch reductions used around (5.4).
check(Q(0) < Q(1, 1)/a <= 1)
check(Q(1, 1) <= Q(4486, 1000))
# For n>=1 and y<=4.486: Ny^2 <= y^2+4.486*n*y.
y = Q(4486, 1000)
n = Q(1)
check((n+1)*y*y <= y*y + Q(4486, 1000)*n*y)

print(f"Cascade spacing rational audit passed: {checks} checks")
