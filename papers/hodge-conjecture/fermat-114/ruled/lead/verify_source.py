"""Hensel lift for the alpha1 ruling, using only integer arithmetic."""

from itertools import accumulate

if not __debug__:
    raise RuntimeError("Enable assertions")

BASE = ("21220100", "212", "1211", "1101100200120")
SIZES = (8, 3, 4, 13)
WEIGHTS = (7, 2, 3, 12)
MONOMIALS = ((3, 0, 1, 0), (1, 1, 5, 0), (2, 5, 0, 0), (0, 0, 0, 2), (0, 1, 1, 0))


def split(v):
    return [v[h - n : h] for n, h in zip(SIZES, accumulate(SIZES))]


def equations(v):
    blocks = split(v)
    out = [0] * 25
    for i, m in enumerate(MONOMIALS):
        shift = 5 if i == 4 else 0
        assert sum(u * w for u, w in zip(m, WEIGHTS)) + (19 if i == 4 else 0) == 24
        r = [0] * shift + [1]
        for n, b in zip(m, blocks):
            for _ in range(n):
                w = [0] * (len(r) + len(b) - 1)
                for s, x in enumerate(b):
                    for j, y in enumerate(r):
                        w[s + j] += x * y
                r = w
        assert len(r) <= 25
        for j, x in enumerate(r):
            out[j] += x
    return out + [sum(blocks[0]) + 1, sum(blocks[2]) + 1, sum(blocks[3]) - 3]


def differential(v):
    # Derivative modulo 3 from a first finite difference modulo 9.
    f = equations(v)
    cols = []
    for i in range(28):
        w = v[:]
        w[i] += 3
        diff = [a - b for a, b in zip(equations(w), f)]
        assert all(x % 3 == 0 for x in diff)
        cols.append([(x // 3) % 3 for x in diff])
    return list(map(list, zip(*cols)))


def solve(M, b):
    w = [r[:] + [v] for r, v in zip(M, b)]
    det = 1
    for i in range(len(M)):
        j = next(j for j in range(i, len(M)) if w[j][i] % 3)
        if j != i:
            w[i], w[j] = w[j], w[i]
            det = -det
        a = w[i][i] % 3
        det = det * a % 3
        w[i] = [x * a % 3 for x in w[i]]
        for j in range(len(M)):
            if i != j:
                w[j] = [(x - w[j][i] * y) % 3 for x, y in zip(w[j], w[i])]
    return det, [row[-1] for row in w]


def check():
    v = list(map(int, "".join(BASE)))
    assert [len(r) for r in BASE] == list(SIZES)
    assert [sum(r) % 3 for r in split(v)] == [2, 2, 2, 0]
    assert all(x % 3 == 0 for x in equations(v))
    M = differential(v)
    det, _ = solve(M, [0] * 28)
    assert det == 1
    velocity = [
        sum((19 * j - 5 * w) * x for j, x in enumerate(r)) % 3
        for w, r in zip(WEIGHTS, split(v))
    ]
    assert velocity == [0, 0, 1, 0]
    print("25 polynomial coefficients vanish mod 3. Augmented determinant", det)
    print("Normalized velocity mod 3", velocity)
    m = 3
    for _ in range(9):
        f = equations(v)
        assert all(x % m == 0 for x in f)
        _, step = solve(M, [-(x // m) % 3 for x in f])
        v = [x + m * y for x, y in zip(v, step)]
        m *= 3
    assert all(x % m == 0 for x in equations(v))
    a, b, c, y = [sum(r) % m for r in split(v)]
    assert (a, c, y) == (m - 1, m - 1, 3) and (b**5 + 10) % m == 0 and b % 3 == 2
    assert differential(v) == M
    print("Lift mod", m, "at t=1", a, b, c, y)
    for key, r in zip("abcy", split(v)):
        print(key, *r)


if __name__ == "__main__":
    check()
