"""Rational row witnesses in the signed profile model at degree 114."""

from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
import sys

D = 114
U = tuple(u for u in range(D) if gcd(u, D) == 1)
BETA = (1, 25, 39, 43, 57, 63, 68, 80, 92, 102)
WORDS = ((1, 7, 78, 79, 86, 91), (1, 13, 43, 72, 103, 110), (1, 13, 43, 80, 102, 103))
RHO = (23, 41, 64, 66, 71, 77)


def prof(word):
    result = [0] * 56
    for x in word:
        x %= D
        assert x != 0
        if x != 57:
            result[min(x, D - x) - 1] += 1 if x < 57 else -1
    return tuple(result)


def chi(u):
    assert u % 3
    return 1 if u % 3 == 1 else -1


def orbit(word):
    return [prof(u * x for x in word) for u in U]


def lin(*pairs):
    scalars, vectors = zip(*pairs)
    assert len(set(map(len, vectors))) == 1
    return tuple(sum(a * b for a, b in zip(scalars, col)) for col in zip(*vectors))


def twist(word):
    return lin(*zip(map(chi, U), orbit(word)))


def dot(x, y):
    assert len(x) == len(y)
    return sum(a * b for a, b in zip(x, y))


def eliminate(v, basis):
    v = tuple(map(F, v))
    for i, b in basis.items():
        if v[i]:
            v = lin((1, v), (-v[i], b))
    return v


def insert(v, basis, width):
    reduced = eliminate(v, basis)
    for i, x in enumerate(reduced[:width]):
        if x:
            basis[i] = tuple(t / x for t in reduced)
            return True
    return False


def blocks():
    for j in range(1, 57):
        yield (2, j), (j, j + 57, -2 * j, 57)
    for j in range(1, 38):
        yield (3, j), (j, j + 38, j + 76, -3 * j)


def build():
    basis, names, generators = {}, [], []
    for name, word in blocks():
        assert all(sum(u * x % D for x in word) == 2 * D for u in U)
        v = prof(word)
        extra = tuple(int(i == len(basis)) for i in range(38))
        if insert(v + extra, basis, 56):
            names.append(name)
            generators.append(v)
    assert len(basis) == 37

    def solve(v):
        r = eliminate(v + (0,) * 38, basis)
        assert not any(r[:56]) and not r[-1]
        coeff = tuple(-x for x in r[56:-1])
        assert lin(*zip(coeff, generators)) == v
        return coeff

    return names, generators, solve


def minor(rows, columns):
    # Rational Gaussian elimination, columns numbered 1..56.
    m = [[F(row[c - 1]) for c in columns] for row in rows]
    n = len(m)
    assert all(len(row) == n for row in m)
    det = F(1)
    for j in range(n):
        i = next(i for i in range(j, n) if m[i][j])
        if i != j:
            det *= -1
            m[i], m[j] = m[j], m[i]
        det *= m[j][j]
        for i in range(j + 1, n):
            if m[i][j]:
                scale = m[i][j] / m[j][j]
                for t in range(j, n):
                    m[i][t] -= scale * m[j][t]
    return det


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert len(U) == 36
    names, generators, solve = build()
    assert names == [(2, j) for j in range(1, 29)] + [(3, j) for j in range(1, 10)]
    b = prof(BETA)
    A = prof([1 + 6 * j for j in range(19)] + [-19])
    B = prof([2 + 6 * j for j in range(19)] + [-38])
    L = lin((2, A), (1, B))  # lambda = 2 L / 9
    assert dot(A, L) == 36 and dot(B, L) == 18
    assert dot(A, B) == 0 and dot(A, A) == dot(B, B) == 18
    assert dot(L, b) == 9 and all(dot(L, x) == 0 for x in generators)
    cols = list(range(2, 38)) + [39]
    assert minor(generators, cols) == 1
    assert minor(generators + [b], cols + [40]) == -1
    S = [tuple(2 * (u * x % D) - D for x in range(1, 57)) for u in U]
    pivot = {}
    for row in S:
        insert(row, pivot, 56)
        assert all(dot(row, v) == 0 for v in generators + [b])
    assert len(pivot) == 18
    print("rank S = 18, minors +1 and -1")

    # Every balanced four-word is (x,y,-a,-b) with the pair keys equal.
    groups = {}
    count = 0
    for x, y in combinations_with_replacement(range(1, D), 2):
        key = tuple((u * x % D) + (u * y % D) for u in U)
        val = dot(L, prof((x, y)))
        assert groups.setdefault(key, val) == val
        count += 1
    assert count == 6441 and len(groups) == 6003
    print("pair keys:", len(groups), "from", count, "pairs; L constant in each")

    V = twist(WORDS[0])
    Vb = twist(BETA)
    assert V == lin((8, A), (2, B)) and Vb == lin((6, A), (6, B))
    assert V != Vb and dot(L, V) == dot(L, Vb) == 324
    assert b != lin((F(1, 36), V))
    assert tuple(sorted(71 * x % D for x in WORDS[0])) == RHO
    assert sorted((1, 25, 43, 57, 102) + (39, 63, 68, 80, 92)) == list(BETA)
    for word in WORDS + (BETA, RHO):
        sign = -1 if word == RHO else 1
        assert twist(word) == lin((sign, Vb if word == BETA else V))
        orb = orbit(word)
        assert len(set(orb)) == 36
        span = {}
        for v in orb:
            insert(v, span, 56)
        assert len(span) == (16 if word == BETA else 18)
        assert not any(lin(*[(1, v) for v in orb]))
        for u, v in zip(U, orb):
            assert sum(u * x % D for x in word) == D * len(word) // 2
            assert dot(L, v) == 9 * chi(u) * sign
            assert v != lin((F(chi(u) * sign, 36), V))
            # zeta^38 = w with w^2 = -1-w, gamma = 1+2w.
            powers = ((1, 0), (0, 1), (-1, -1))
            assert lin((1, powers[2 * u % 3]), (-1, powers[u % 3])) == (
                -chi(u),
                -2 * chi(u),
            )
    print("five twists and 180 orbit coordinates checked")
    assert len({pow(2, j, 19) for j in range(18)}) == 18
    assert pow(2, 9, 19) == 18
    for k in range(3):
        coset = {pow(2, k + 3 * j, 19) for j in range(6)}
        assert lin(
            *[(chi(u), v) for u, v in zip(U, orbit(BETA)) if u % 19 in coset]
        ) == lin((2, A), (2, B))
    print("orbit ranks 18, 18, 18, 16 and beta cubic-period cancellation checked")
    targets = [lin((18, b), (F(-1, 2), V))]
    targets += [lin((1, b), (-1, prof(word))) for word in WORDS]
    targets += [lin((1, b), (1, prof(RHO))), lin((1, A), (-2, B))]
    rows = [solve(v) for v in targets]
    assert all(x.denominator == 1 for col in rows for x in col)
    assert V[1] == 2  # V/36 requires denominator 18
    output = "type,j,18beta-V/2,beta-a0,beta-a1,beta-a2,beta+rho,A-2B\n"
    for label, entries in zip(names, zip(*rows)):
        output += ",".join(map(str, label + entries)) + "\n"
    if sys.argv[1:] == ["--csv"]:
        return output
    assert not sys.argv[1:]
    assert Path(__file__).with_name("witness.csv").read_bytes() == output.encode(
        "ascii"
    )
    print("all six integral certificates agree on all 56 coordinates, CSV exact")


if __name__ == "__main__":
    if sys.argv[1:] == ["--csv"]:
        from contextlib import redirect_stdout
        from io import StringIO

        with redirect_stdout(StringIO()):
            output = main()
        sys.stdout.write(output)
    else:
        main()
