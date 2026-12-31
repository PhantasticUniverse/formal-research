"""Reconstruct the square of a candidate period from 18 exact intersections.

Usage: python3 -IB moments.py PACKET m0 ... m17
PACKET = 0, 1 or 2. Rational data use numerator/denominator. Without arguments
the script prints target data and runs exact synthetic controls.
"""
from itertools import product
from math import comb, prod
import sys
from sympy import Matrix, Rational
from sympy.polys.matrices import DomainMatrix


def inverse(M):
    # Force exact field elimination, including on SymPy 1.12.
    result = DomainMatrix.from_Matrix(M).to_field().inv().to_Matrix()
    assert result * M == Matrix.eye(M.rows)
    return result


d = 114
N = d**5
reps = [(1, 7, 78, 79, 86, 91), (1, 13, 43, 72, 103, 110), (1, 13, 43, 80, 102, 103)]
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def ram(n):
    return prod(p-1 if n % p == 0 else -1 for p in (2, 3, 19))


def system(a):
    # Tr_K/Q(w_a * zeta^k), w_a = product(1 - zeta^a_i).
    terms = [(sum(x*y for x, y in zip(a, mask)), (-1)**sum(mask))
             for mask in product((0, 1), repeat=6)]
    t = [sum(sign * ram(k+v) for v, sign in terms) for k in range(d)]
    assert t[0] == 152 and all(t[k] == t[-k] for k in range(1, d))
    return Rational(3, N) * Matrix(18, 18, lambda i, j: sum(
        comb(int(j), k) * t[int(i+j-2*k) % d] for k in range(int(j)+1)))


def parse(value):
    num, sep, den = value.partition("/")
    return Rational(int(num), int(den) if sep else 1)


def recover(i, moments):
    if i not in range(3) or len(moments) != 18:
        raise ValueError("Supply packet 0, 1 or 2 and 18 projected intersections")
    if not all(v.is_Rational for v in moments):
        raise ValueError("Finite rational moments required")
    col = inverse(system(reps[i])) * Matrix(moments)
    print("q^2 in ascending powers of zeta+zeta^-1:", *col)
    if col.is_zero_matrix:
        print("Zero projection.")
    elif list(col) == [1] + [0]*17:
        print("Target up to sign. An oriented check is still required.")
    else:
        print("Nonzero data. These do not certify a surface or the sign.")


def check():
    for i, a in enumerate(reps):
        M = system(a)
        inv = inverse(M)
        target = M[:, 0]
        assert target[0] == Rational(1, 42224004)
        print("packet", i, "rank 18, target moments", *target)
        # For q = 2 + zeta + zeta^-1, expand the five rotations directly.
        t = list(target)
        for k in (18, 19):
            t.append(Rational(3, N) * sum(
                ((-1)**mask.bit_count()) * ram(k+sum(a[l] for l in range(6) if mask >> l & 1))
                for mask in range(64)))
        mixed = Matrix([sum(c*t[abs(k+j)] for j, c in zip(range(-2, 3), (1, 4, 6, 4, 1)))
                        for k in range(18)])
        assert list(inv * mixed) == [4, 4, 1] + [0]*15
        assert (inv * Matrix.zeros(18, 1)).is_zero_matrix
    print("Three exact inversions passed. Synthetic controls only.")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        check()
    else:
        recover(int(sys.argv[1]), list(map(parse, sys.argv[2:])))
