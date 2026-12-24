# Regression test for Matrix_gfpn_dense with a user-supplied GF(49) modulus.
# Run with: sage regression_test.sage
# This is intentionally a correctness test: Sage 10.9 fails the dense-product assertion.
R.<x> = GF(7)[]
F.<b> = GF(49, modulus=x^2 + x - 1)
M = matrix(F, [[b]])
# Control: the generic sparse backend obeys the same field arithmetic.
Ms = matrix(F, [[b]], sparse=True)
assert (Ms*Ms)[0, 0] == b*b
assert b*b == 6*b + 1
assert (M*M)[0, 0] == b*b
print("GF(49) non-Conway Matrix_gfpn_dense regression: PASS")
