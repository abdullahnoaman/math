"""Finite Vandermonde denominator audit (DVR analogue only).

For every subset S of {0,...,7}, with 1 <= |S| <= 6, form the evaluation
Vandermonde matrix M[i,j] = S[i]**j.  Gaussian elimination over ``Fraction``
computes (P*M)^(-1), for p in {2,3,5} and P=p**a, a in {0,1,3}.  The check is
the elementary DVR analogue of the claimed threshold; it is not a Beal proof
or a statement about integral points.
"""

from fractions import Fraction
from itertools import combinations


def invert(matrix):
    n = len(matrix)
    aug = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)]
           for i, row in enumerate(matrix)]
    for col in range(n):
        pivot = next((r for r in range(col, n) if aug[r][col]), None)
        if pivot is None:
            raise AssertionError("singular Vandermonde matrix")
        aug[col], aug[pivot] = aug[pivot], aug[col]
        q = aug[col][col]
        aug[col] = [x / q for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col]:
                q = aug[r][col]
                aug[r] = [x - q * y for x, y in zip(aug[r], aug[col])]
    return [row[n:] for row in aug]


def valuation(n, p):
    n = abs(n)
    out = 0
    while n and n % p == 0:
        n //= p
        out += 1
    return out


def denominator_valuation(q, p):
    return valuation(q.denominator, p)


def expected_threshold(nodes, p, a):
    row_bounds = []
    for i, x in enumerate(nodes):
        row_bounds.append(sum(valuation(x - y, p) for j, y in enumerate(nodes) if i != j))
    return a + max(row_bounds)


def main():
    total = passed = 0
    by_size = {k: 0 for k in range(1, 7)}
    for k in range(1, 7):
        for nodes in combinations(range(8), k):
            m = [[x ** j for j in range(k)] for x in nodes]
            for p in (2, 3, 5):
                for a in (0, 1, 3):
                    scaled = [[p ** a * x for x in row] for row in m]
                    inv = invert(scaled)
                    observed = max(denominator_valuation(q, p) for row in inv for q in row)
                    expected = expected_threshold(nodes, p, a)
                    total += 1
                    if observed != expected:
                        raise AssertionError(
                            f"nodes={nodes}, p={p}, a={a}: observed {observed}, expected {expected}"
                        )
                    passed += 1
                    by_size[k] += 1
    print("DVR analogue only: rational inverse Vandermonde threshold audit")
    print(f"passed={passed} total={total}")
    print("counts_by_subset_size=" + ", ".join(f"{k}:{v}" for k, v in by_size.items()))


if __name__ == "__main__":
    main()
