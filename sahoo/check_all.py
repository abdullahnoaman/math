"""Independent column elimination for all entries in arXiv:2509.21083v1, Cor. 1.12."""
from math import isqrt

PRIMES = (5, 7, 11, 13, 19, 23, 37, 47, 53, 59, 61, 67, 71, 79, 83,
          101, 103, 107, 131, 139, 149, 163, 167, 173, 179, 181, 191, 197, 199)


def signature_rank(r):
    """Columns are real places. Bit zero is the sign of -1."""
    n = (r - 1) // 2
    pivots = {}
    for k in range(1, n + 1):
        column = 1
        for a in range(2, n + 1):
            column |= ((2 * a * k // r) % 2) << (a - 1)
        while column:
            lead = column.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = column
                break
            column ^= pivots[lead]
    return len(pivots)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    assert len(set(PRIMES)) == len(PRIMES) == 29
    failures = {}
    print("conductor dimension circular_rank order_of_2_mod_sign")
    for r in PRIMES:
        assert all(r % d for d in range(2, isqrt(r) + 1))
        n = (r - 1) // 2
        rank = signature_rank(r)
        order = next(d for d in range(1, n + 1) if pow(2, d, r) in (1, r - 1))
        print(r, n, rank, order)
        if rank < n:
            failures[r] = (rank, n)
            assert order == n and r % 8 != 1
    assert failures == {163: (79, 81), 197: (95, 98)}
    print("Only these circular signature matrices are deficient:", failures)
