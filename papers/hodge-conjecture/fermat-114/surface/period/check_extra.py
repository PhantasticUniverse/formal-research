"""Coordinate divisor test for small degrees in EXTRA.md. Standard library."""

from itertools import combinations, product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

P = (1, 13, 43)
Q = [(23, 12, 22), (42, 11, 4), (34, 12, 11)]
pairs = list(combinations(range(3), 2)) + list(combinations(range(3, 6), 2))


def rows(e, q, du, dv):
    weights = P + tuple(-x for x in q)
    capacity = (e,) * 6 + (du,) * 3 + (dv,) * 3
    for size in (1, 2, 3):
        for subset in combinations(range(6), size):
            for values in product(range(1, e + 1), repeat=size):
                v = [0] * 6
                for i, a in zip(subset, values):
                    v[i] = a
                if sum(x * y for x, y in zip(v, weights)) % 114:
                    continue
                r = tuple(v) + tuple(min(v[i], v[j]) for i, j in pairs)
                if all(a <= b for a, b in zip(r, capacity)):
                    yield r


def possible(e, q, n, m):
    options = list(rows(e, q, e - n, e - m))

    @lru_cache(None)
    def fill(left):
        if not any(left[:6]):
            return True
        i = next(i for i in range(6) if left[i])
        for row in options:
            if row[i] and all(x >= y for x, y in zip(left, row)):
                if fill(tuple(x - y for x, y in zip(left, row))):
                    return True
        return False

    return fill((e,) * 6 + (e - n,) * 3 + (e - m,) * 3)


for e, lower in [(7, 48), (8, 48), (13, 160)]:
    allowed = [
        (i, n, m)
        for i, q in enumerate(Q)
        for n, m in product(range(1, e + 1), repeat=2)
        if n * m >= lower and possible(e, q, n, m)
    ]
    print("degree", e, "surviving (packet, n_u, n_v)", allowed)
    assert allowed == ([(1, 6, 8)] if e == 8 else [])

for p in (13, 43):
    assert all(
        (p * a - q * b) % 114 for q in Q[1] for a, b in product(range(1, 9), repeat=2)
    )
    assert all((57 + 6 * p - q * b) % 114 for q in Q[1] for b in range(9))
print("The exceptional (1, 6, 8) case is excluded by the moving divisors.")
