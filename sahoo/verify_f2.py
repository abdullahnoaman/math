#!/usr/bin/env python3
"""Exact GF(2) audit of the two Sahoo sign matrices.

No floating point, algebra-system calls, or class-number inference occur here.
Rows are (-1, eta_2, ..., eta_n), columns are real places k=1,...,n.
"""

CASES = {
    163: [2, 5, 6, 7, 8, 9, 10, 12, 13, 16, 17, 21, 22, 23, 25, 26, 27,
          28, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 45, 46,
          47, 48, 50, 53, 54, 56, 57, 58, 59, 60, 61, 62, 64, 65, 67, 72,
          74, 76, 77, 78, 80],
    197: [4, 6, 8, 13, 14, 15, 16, 19, 20, 22, 24, 25, 27, 33, 35, 36,
          37, 39, 44, 45, 46, 47, 48, 50, 51, 53, 56, 58, 62, 63, 65, 67,
          68, 69, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87,
          88, 90, 91, 92, 93, 94, 96],
}


def row(r, a):
    n = (r - 1) // 2
    if a == 1:  # the row for -1
        return (1 << n) - 1
    return sum(1 << (k - 1) for k in range(1, n + 1)
               if (a * k) % r > n)


def rank_gf2(rows):
    """Rank by deterministic pivot elimination on integer bit vectors."""
    pivots = {}
    for value in rows:
        x = value
        while x:
            p = x.bit_length() - 1
            if p in pivots:
                x ^= pivots[p]
            else:
                pivots[p] = x
                break
    return len(pivots)


def xor_rows(r, indices):
    x = 0
    for a in indices:
        x ^= r[a - 1]  # rows are stored for a=1,...,n
    return x


def main():
    for r, witness in CASES.items():
        n = (r - 1) // 2
        rows = [row(r, a) for a in range(1, n + 1)]
        rank = rank_gf2(rows)
        assert len(set(witness)) == len(witness)
        assert all(2 <= a <= n for a in witness)
        certificate = xor_rows(rows, witness)
        assert certificate == 0, (r, hex(certificate))
        assert witness, r
        print(f"r={r} n={n} rank={rank} deficiency={n-rank} "
              f"witness_weight={len(witness)} kernel_zero=YES")
        print("witness=" + ",".join(map(str, witness)))
        assert (rank, n) == ({163: (79, 81), 197: (95, 98)}[r])


if __name__ == "__main__":
    main()
