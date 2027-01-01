"""Integral exterior and Euler calculations for two rank-eight presentations."""

from itertools import combinations, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Enable assertions")

# Real derivative rows for maps to E, in a single E x E slot.
rows = {
    "0": ((0, 0, 0, 0), (0, 0, 0, 0)),
    "x": ((1, 0, 0, 0), (0, 1, 0, 0)),
    "y": ((0, 0, 1, 0), (0, 0, 0, 1)),
    "+": ((1, 0, 1, 0), (0, 1, 0, 1)),
    "i": ((1, 0, 0, -1), (0, 1, 1, 0)),
}


def pullback(pair):
    u, v = pair
    return {
        (1 << i) + (1 << j): u[i] * v[j] - v[i] * u[j]
        for i, j in combinations(range(4), 2)
        if u[i] * v[j] != u[j] * v[i]
    }


forms = {j: pullback(v) for j, v in rows.items()}


def add(v, w, c=1):
    for k, a in w.items():
        x = v.get(k, 0) + c * a
        if x:
            v[k] = x
        else:
            v.pop(k, None)
    return v


def wedge(v, w):
    h = {}
    for k, x in v.items():
        for j, y in w.items():
            if k & j:
                continue
            inv = sum(
                (k >> (i + 1)).bit_count()
                for i in range(j.bit_length())
                if (j >> i) & 1
            )
            add(h, {k | j: x * y * (-1) ** inv})
    return h


def tensor(vs):
    v = {0: 1}
    for i, w in enumerate(vs):
        v = {k | (j << (4 * i)): x * y for k, x in v.items() for j, y in w.items()}
    return v


def times(z, w):
    return z[0] * w[0] - z[1] * w[1], z[1] * w[0] + z[0] * w[1]


def gaussian(vs):
    z = (1, 0)
    for w in vs:
        z = times(z, w)
    return z


def target(model):
    if model == "rotation":
        return {3: 1, 12: -1}, {9: 1, 6: -1}
    return {5: 1, 10: 1}, {6: 1, 9: -1}


def expansion(model):
    weights = (
        {"x": (1, -1), "y": (-1, -1), "+": (0, 1), "0": (0, 1)}
        if model == "rotation"
        else {"i": (1, 0), "+": (0, -1), "x": (-1, 1), "y": (-1, 1), "0": (1, -1)}
    )
    coeff = {}
    for word in product(weights, repeat=4):
        a, b = gaussian(weights[j] for j in word)
        coeff[word] = -2 * a + 7 * b
    return coeff


def degree(symbol, a, b, model):
    if model == "rotation":
        u = (a, 0, b, 0)
        v = (0, a, 0, b)
    else:
        u = (a, b, a, -b)
        v = (-b, a, b, a)
    x, y = rows[symbol]

    def dot(r, s):
        return sum(i * j for i, j in zip(r, s))

    return dot(x, u) * dot(y, v) - dot(x, v) * dot(y, u)


def check(model):
    A, B = target(model)
    top = {15: -2}
    theta = {3: 1, 12: 1}
    assert wedge(A, A) == wedge(B, B) == top and not wedge(A, B)
    assert not wedge(theta, A) and not wedge(theta, B)
    for d in forms.values():
        assert not wedge(d, d)
    R, imag = {}, {}
    for t in product([0, 1], repeat=4):
        add(
            (R, imag)[sum(t) % 2],
            tensor([B if i else A for i in t]),
            (-1) ** (sum(t) // 2),
        )
    assert len(R) == len(imag) == 128 and not set(R) & set(imag)
    assert wedge(R, R) == wedge(imag, imag) == {65535: 128} and not wedge(R, imag)
    W = add(add({}, R, -2), imag, 7)
    assert wedge(W, W) == {65535: 6784}
    coeff = expansion(model)
    tot = {}
    for word, m in coeff.items():
        add(tot, tensor([add({0: 1}, forms[j]) for j in word]), m)
    assert tot == W and sum(coeff.values()) == 0
    N = sum(m for m in coeff.values() if m > 0)
    assert N == (1264 if model == "rotation" else 3180)
    r = N + 8
    shift = (r + N) // 2
    assert 8 * shift == 4 * (r + N)
    assert 8**4 >= r and 4 * (4 - 2) == 8
    polar = [r * (4 - shift) ** j - N * (-4 - shift) ** j for j in range(9)]
    assert polar[0:2] == [8, 0] and polar[4] < 0
    chi = sum((-1) ** j * comb(8, j) * polar[j] * polar[8 - j] for j in range(9)) + 6784
    assert chi == 6784 - 2 * N * r * 8**8 < 0
    factor = 1 if model == "rotation" else 16

    def primitive(a, b):
        val = sum(
            m * prod(degree(j, a, b, model) for j in word) for word, m in coeff.items()
        )
        x, y = gaussian([(a, b)] * 8)
        assert val == factor * (-2 * x + 7 * y)
        return val

    def sl(a, b):
        norm = (a * a + b * b) * (1 if model == "rotation" else 2)
        return primitive(a, b) + polar[4] * norm**4

    assert 625 * sl(1, 0) - sl(2, 1) == factor * 48
    for a, b in product(range(-4, 5), repeat=2):
        assert ((a * a + b * b) ** 4 * sl(1, 0) - sl(a, b)) % (48 * factor) == 0
    fmrank = r * 9**8 - N
    print(model, "rank P=rank Q", N, "rank ambient", r, "determinant twist", -shift)
    print("polar ch4 coefficient", polar[4], "chi(End)", chi, "FM rank", fmrank)
    print("slices", sl(1, 0), sl(2, 1), "Delta", 625 * sl(1, 0) - sl(2, 1))


if __name__ == "__main__":
    for model in ["rotation", "diagonal"]:
        check(model)
