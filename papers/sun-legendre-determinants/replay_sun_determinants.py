"""Replay Sun's full and truncated Legendre determinants over the integers."""

from argparse import ArgumentParser
from itertools import combinations, product
from math import gcd, isqrt


def determinant(matrix):
    """Fraction-free Bareiss elimination with row pivoting."""
    entries = [row[:] for row in matrix]
    size = len(entries)
    if size == 0:
        return 1
    sign = previous_pivot = 1
    for k in range(size - 1):
        pivot_row = next((i for i in range(k, size) if entries[i][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            entries[k], entries[pivot_row] = entries[pivot_row], entries[k]
            sign = -sign
        pivot = entries[k][k]
        for row in entries[k + 1 :]:
            entry = row[k]
            for j in range(k + 1, size):
                row[j] = (pivot * row[j] - entry * entries[k][j]) // previous_pivot
            row[k] = 0
        previous_pivot = pivot
    return sign * entries[-1][-1]


def class_number(p):
    """Count primitive reduced positive forms of fundamental discriminant -p."""
    count = 0
    for a in range(1, isqrt(p // 3) + 1):
        for b in range(-a, a + 1):
            c, remainder = divmod(b * b + p, 4 * a)
            if remainder or c < a or gcd(a, b, c) != 1:
                continue
            if b < 0 and (abs(b) == a or c == a):
                continue
            count += 1
    return count


def check_complementary_minors(p, base, base_det, v):
    """Compare complementary formulas with direct retained determinants."""
    indices = range(len(v))
    odd = p % 4 == 3
    all_sizes = range(1, len(v) + 1)
    sizes = all_sizes if p <= 13 else (2,)
    scaled_inverse = [[base[k][j] - 2 * v[k] for k in indices] for j in indices]
    for w in (0, 1):
        boundary = [
            [
                base[j][k] - 2 * v[j] - (0 if odd else 2 * v[k]) + w * v[j] * v[k]
                for k in indices
            ]
            for j in indices
        ]
        scaled_q = [
            sum((2 - w * v[j]) * scaled_inverse[j][k] for j in indices) for k in indices
        ]
        for size in sizes:
            for deleted in combinations(indices, size):
                retained = [j for j in indices if j not in deleted]
                direct = determinant(
                    [[boundary[j][k] for k in retained] for j in retained]
                )
                if odd:
                    minor = [[scaled_inverse[j][k] for k in deleted] for j in deleted]
                    updated = [
                        [scaled_inverse[j][k] + scaled_q[k] for k in deleted]
                        for j in deleted
                    ]
                    det_minor = determinant(minor)
                    contraction = determinant(updated) - det_minor
                    expected = base_det * ((p - w * sum(v)) * det_minor - contraction)
                    assert direct * p**size == expected, (p, deleted, w)
                else:
                    det_minor = determinant(
                        [[base[j][k] for k in deleted] for j in deleted]
                    )
                    updated = [[base[j][k] + 1 for k in deleted] for j in deleted]
                    contraction = determinant(updated) - det_minor
                    expected = base_det * p**2 * (p * det_minor - w * contraction)
                    assert direct * p ** (size + 1) == expected, (p, deleted, w)


def check_prime(p):
    m = (p - 1) // 2
    residues = {j * j % p for j in range(1, m + 1)}
    chi = [0] + [1 if j in residues else -1 for j in range(1, p)]
    small = range(1, m + 1)
    imbalance = sum(chi[j] for j in small)
    base = [[chi[j + k] + chi[(j - k) % p] for k in small] for j in small]
    even = p % 4 == 1
    if even:
        assert imbalance == 0
        base_det = chi[2] * p ** ((p - 5) // 4)
        odd_block = [[chi[j + k] - chi[(j - k) % p] for k in small] for j in small]
        contraction = sum(
            chi[j] * odd_block[j - 1][k - 1] * chi[k] for j in small for k in small
        )
        assert contraction % 4 == 0
        x_p = -((-1) ** ((p - 1) // 4)) * (contraction // 4)
        small_x = {5: 1, 13: -3, 17: 2, 29: 7, 37: -7, 41: 8, 53: 3, 61: 15}
        if p in small_x:
            assert x_p == small_x[p]
        for y, z in product((0, 1), repeat=2):
            bordered_odd = [
                [
                    chi[j + k] - chi[(j - k) % p] + y * chi[j] + z * chi[k]
                    for k in range(m + 1)
                ]
                for j in range(m + 1)
            ]
            assert determinant(bordered_odd) == 4 * p ** ((p - 5) // 4) * x_p * y * z
    else:
        h = class_number(p)
        assert h % 2 == 1 and imbalance == (2 - chi[2]) * h
        base_det = (-1) ** ((h - 1) // 2) * p ** ((p - 3) // 4)
        contractions = [
            sum(base[r - 1][k - 1] * chi[k] for k in small) - imbalance * chi[2 * r]
            for r in small
        ]
        assert all(value % 2 == 0 for value in contractions)
        listed_m = {7: 2, 11: 1, 19: -3, 23: -1, 31: 3, 43: 1, 47: 0, 59: 8}
        if p in listed_m:
            assert contractions[-1] == 2 * listed_m[p]

    assert determinant(base) == base_det
    if p <= 31:
        check_complementary_minors(p, base, base_det, [chi[j] for j in small])
    assert determinant(
        [[base[j - 1][k - 1] + chi[j * k % p] for k in small] for j in small]
    ) == base_det * (1 - imbalance)

    # Each variable changes a rank-one matrix. The binary grid checks every
    # coefficient of the resulting multiaffine determinant polynomial.
    deletions = small if p <= 31 else (1, m // 2, m)
    for x, y, z, w in product((0, 1), repeat=4):
        matrix = [
            [
                x
                + chi[j + k]
                + chi[(j - k) % p]
                + y * chi[j]
                + z * chi[k]
                + w * chi[j * k % p]
                for k in range(m + 1)
            ]
            for j in range(m + 1)
        ]
        update = w * x - (y + 2) * z
        full_factor = p * p * x if even else p * x - imbalance * update
        assert determinant(matrix) == base_det * full_factor
        for r in deletions:
            retained = [j for j in range(m + 1) if j != r]
            actual = determinant([[matrix[j][k] for k in retained] for j in retained])
            if even:
                expected = base_det * ((p * chi[2 * r] - w) * x + (y + 2) * (z + 2))
            else:
                expected = (base_det // p) * (
                    p * chi[2 * r] * x + contractions[r - 1] * update
                )
            assert actual == expected, (p, r, x, y, z, w, actual, expected)
            if (p, r, x, y, z, w) == (7, 3, 0, 0, 1, 0):
                assert actual == -8


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=101)
    args = parser.parse_args()
    primes = [
        p
        for p in range(5, args.limit + 1, 2)
        if all(p % divisor for divisor in range(3, isqrt(p) + 1, 2))
    ]
    for prime in primes:
        check_prime(prime)
    print(
        f"Exact determinant identities passed for {len(primes)} primes up to {args.limit}."
    )
    if args.limit >= 7:
        print("Printed equation (3.25) at p=7, (x,y,z,w)=(0,0,1,0): determinant -8.")
    if args.limit >= 41:
        print("Remark 3.5 at p=41: x_41 = 8 (the printed table gives 6).")
