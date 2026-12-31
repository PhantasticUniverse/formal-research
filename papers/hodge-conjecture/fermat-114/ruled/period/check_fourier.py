"""Exact short-vector enumeration for the full-lift obstruction. Python 3.10+."""

from fractions import Fraction as Q
from math import factorial
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

LIMIT = 82
SCALE = 10**10


def cosines():
    """Floor approximations to SCALE * 2*cos(2*pi*t/57), error < 2."""

    def atan(d, n):
        return sum(Q((-1) ** k, (2 * k + 1) * d ** (2 * k + 1)) for k in range(n))

    lo = 16 * atan(5, 12) - 4 * atan(239, 13)
    hi = 16 * atan(5, 13) - 4 * atan(239, 12)
    assert 0 < lo < hi < 4
    assert 2 * SCALE * (hi - lo + Q(4**28, factorial(28))) < 1
    table = []
    for t in range(57):
        x = 2 * lo * min(t, 57 - t) / 57
        p = sum((-1) ** k * x ** (2 * k) / factorial(2 * k) for k in range(14))
        table.append((2 * SCALE * p) // 1)
    return table


T = cosines()
# The real embeddings have omega fixed and xi mapped to xi^r.
A = [[T[(19 + 3 * r * j) % 57] for r in range(1, 19)] for j in range(19)]
assert A[0][0] in (-SCALE - 1, -SCALE, -SCALE + 1)


def pairs(k):
    budget = (LIMIT * k - 12 * k * k) // 24
    # a^2+b^2-ab >= 3a^2/4 and likewise for b.
    assert budget <= 5
    pool = sorted(
        (a * a + b * b - a * b, a, b)
        for a, b in product(range(-2, 3), repeat=2)
        if a or b
    )

    def visit(left, target, low, acc):
        if target == 0:
            yield acc
        for i in range(low, len(pool)):
            cost, a, b = pool[i]
            if cost > left:
                break
            if abs(target - a - b) <= 2 * (left - cost):
                yield from visit(left - cost, target - a - b, i, acc + [(a, b)])

    yield from visit(budget, k, 0, [])


def assignments(multiset):
    # Multiply indices by a unit mod 19 so the first ordered pair sits at 1.
    def visit(i, data):
        if i == len(multiset):
            yield data
            return
        a, b = multiset[i]
        for j in range(1, 2 if i == 0 else 10):
            if data[j] or data[-j]:
                continue
            nxt = data[:]
            nxt[j], nxt[-j] = a, b
            yield from visit(i + 1, nxt)

    yield from visit(0, [0] * 19)


def survivors():
    result = set()
    for k in range(1, LIMIT // 12 + 1):
        count = 0
        for bag in pairs(k):
            error = 2 * sum(abs(a) + abs(b) for a, b in bag)
            for data in assignments(bag):
                count += 1
                terms = [(a, A[j]) for j, a in enumerate(data) if a]
                for r in range(18):
                    value = SCALE * k + sum(a * row[r] for a, row in terms)
                    if value + error <= 0 or 12 * (value - error) > LIMIT * SCALE:
                        break
                else:
                    data[0] = -k
                    assert sum(data) == 0
                    result.add(
                        min(
                            tuple(data[j * u % 19] for j in range(19))
                            for u in range(1, 19)
                        )
                    )
        print("k", k, "placements tested", count)
    return sorted(result)


def norm(c):
    # Symmetric coefficients give U=-sum c_j xi^j in Q(xi+xi^-1).
    # The determinant over Q(xi) is the square of the real norm.
    assert all(c[j] == c[-j] for j in range(19))
    M = [[-c[(i - j) % 19] + c[(18 - j) % 19] for j in range(18)] for i in range(18)]
    prev = 1
    for k in range(17):
        pivot = M[k][k]
        assert pivot
        for i in range(k + 1, 18):
            for j in range(k + 1, 18):
                num = pivot * M[i][j] - M[i][k] * M[k][j]
                assert num % prev == 0
                M[i][j] = num // prev
        prev = pivot
    return M[-1][-1]


if __name__ == "__main__":
    out = survivors()
    for c in out:
        print("orbit", c, "norm to Q from K+", norm(c))
    assert len(out) == 2
    assert sorted(norm(c) for c in out) == [19**2, (19 * 37 * 113) ** 2]
    assert 113 % 57 == 56
    print(
        "Only the two symmetric orbits remain. See FOURIER.md for the ideal obstructions."
    )


def rotation_traces():
    from math import prod

    def ram(j):
        return prod(p - 1 if j % p == 0 else -1 for p in (2, 3, 19))

    # sqrt(57) = s_38 * product_{j=1}^9 s_(6j).
    # Each s_(2m) = i*(zeta^(-m)-zeta^m), and i^10 = -1.
    J = [19] + list(range(3, 28, 3))
    for j, ta, tb in [(0, 36, 0), (1, -1, -57), (57, -36, 0)]:
        assert ram(j) == ta
        assert (
            -sum(
                prod(s) * ram(j + sum(m * a for m, a in zip(J, s)))
                for s in product((1, -1), repeat=10)
            )
            == tb
        )
    assert 36 * 114 == 456 * 9 and 456 == 2 * 12 * 19
    print("Rotation traces verified for exponents 0, 1 and 57.")


if __name__ == "__main__":
    rotation_traces()
