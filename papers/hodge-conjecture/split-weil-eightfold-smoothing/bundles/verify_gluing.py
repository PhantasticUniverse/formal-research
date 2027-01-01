"""Exact character, index and period computations for the product construction."""

from fractions import Fraction
from itertools import product

from verify_presentation import add, gaussian, pullback, target, tensor, times, wedge

if not __debug__:
    raise RuntimeError("Enable assertions")

# A letter specifies the elliptic quotient. Integers are signed powers.
ONE, ZERO, IMAG = (1, 0), (0, 0), (0, 1)
UNITS = (ONE, IMAG, (-1, 0), (0, -1))
MAP = {
    "x": (ONE, ZERO),
    "y": (ZERO, ONE),
    "p": (ONE, ONE),
    "i": (ONE, IMAG),
    "m": (ONE, (-1, 0)),
    ".": (ZERO, ZERO),
}
S = [
    ("x", -1, "p", 1),
    ("y", -1, "p", 1),
    ("p", 1, "x", -1),
    ("p", 1, "y", -1),
    ("i", -1, "i", 1),
    ("i", 1, "m", -1),
]
P = [
    ("x", 1, "i", 1),
    ("y", 1, "i", 1),
    ("p", 1, "p", 1),
    ("i", 1, "x", 1),
    ("i", 1, "y", 1),
    ("i", 1, "m", 1),
]
N = [("p", -3, ".", 0), ("i", -3, ".", 0), (".", 0, "p", -3), (".", 0, "i", -3)]
PARENTS = [2, 5, 0, 4]
LINES = S + P + N
PHASES = range(4)


def slot(word, j, k):
    name, power = word[2 * j : 2 * j + 2]
    a, b = MAP[name]
    return (times(a, UNITS[k if not j else 0]), b), power


def line_ch(word, k):
    pieces = []
    for j in (0, 1):
        ((a, b), (c, d)), n = slot(word, j, k)
        h = pullback(((a, -b, c, -d), (b, a, d, c)))
        assert not wedge(h, h)
        pieces.append(add({0: 1}, h, n))
    return tensor(pieces)


def primitive(k):
    # dz0 dz1 dbar(w0) dbar(w1) = -alpha0 alpha1
    a, b = target("diagonal")
    re = add(tensor([b, b]), tensor([a, a]), -1)
    im = add(tensor([a, b]), tensor([b, a]))
    u, v = UNITS[k]
    return add(add({}, re, u), im, v)


def det_norm(v, w):
    a, b = v
    c, d = w
    return sum((x - y) ** 2 for x, y in zip(times(a, d), times(b, c)))


def signature(source, k, dest, other):
    """Negative and positive indices, absolute Euler number on both full slots."""
    signs = []
    degree = 1
    for j in (0, 1):
        a, x = slot(source, j, k)
        b, y = slot(dest, j, other)
        f = det_norm(a, b)
        degree *= abs(x * y) * f
        if f:
            signs.extend([-x, y])
        elif x and y:
            # Both primitive maps, so proportionality is by a Gaussian unit.
            assert any(tuple(times(c, u) for c in a) == b for u in UNITS)
            signs.append(y - x)
        else:
            signs.append(y - x)
    return sum(t < 0 for t in signs), sum(t > 0 for t in signs), degree


def factors():
    h = {3: 1, 12: 1}
    theta = add(tensor([h, {0: 1}]), tensor([{0: 1}, h]))
    assert 4 * Fraction(3, 2) ** 4 == Fraction(81, 4)
    for k in PHASES:
        ch = {}
        for word in LINES:
            add(ch, line_ch(word, k))
        assert ch == add({0: 16}, primitive(k))
        assert not wedge(theta, primitive(k))
        assert wedge(primitive(k), primitive(k)) == {255: 8}
        assert line_ch(S[1], k) == line_ch(S[1], 0)
        assert S[1][1::2] == (-1, 1)
        assert len(set(PARENTS)) == 4 and 1 not in PARENTS
        for n, parent in zip(N, PARENTS):
            s = S[parent]
            assert signature(s, k, n, k) == (1, 1, 0)
            assert [n[j] for j in (0, 2) if n[j] != "."] == [
                s[j] for j in (0, 2) if s[j + 1] == 1
            ]
    # Exact dimensions for distinct factors. Degenerate differences are
    # killed by the flat twists, except the specified four internal links.
    arrows = {}
    for k, other in product(PHASES, repeat=2):
        count = 0
        links = []
        for a, b in product(range(16), repeat=2):
            neg, pos, degree = signature(LINES[a], k, LINES[b], other)
            # Independent Euler check via the actual exterior product.
            src = {
                mask: x * (-1) ** (mask.bit_count() // 2)
                for mask, x in line_ch(LINES[a], k).items()
            }
            chi = wedge(src, line_ch(LINES[b], other)).get(255, 0)
            assert chi == (-1) ** neg * degree
            if not degree:
                continue
            assert neg and pos and neg + pos == 4
            if neg == 1:
                assert a < 6 and 6 <= b < 12
                links.append((a, b))
                count += degree
        if k != other:
            arrows[k, other] = count
            continue
        links.extend((i, 12 + j) for j, i in enumerate(PARENTS))
        seen = {0}
        for _ in range(16):
            for a, b in links:
                if a in seen or b in seen:
                    seen.update([a, b])
        assert len(seen) == 16
        assert len(links) == 24
        # The P lines are sinks. No constrained degenerate pair involves P.
        assert all(b >= 6 and a < 6 for a, b in links)
    print("rank-16 factors: connected 16-line diagrams, 24 source-to-target links each")
    print("distinct-phase Ext1 dimensions by shift", [arrows[0, k] for k in (1, 2, 3)])
    assert all(
        count == (0, 64, 76, 56)[(other - k) % 4]
        for (k, other), count in arrows.items()
    )
    return arrows


def cross(a, b):
    return {x | (y << 8): u * v for x, u in a.items() for y, v in b.items()}


def euler(a, b, top=255):
    return wedge({m: v * (-1) ** (m.bit_count() // 2) for m, v in a.items()}, b).get(
        top, 0
    )


def product_character(arrows):
    forms = [add({0: 16}, primitive(k)) for k in PHASES] + [{0: 1}]
    for k, other in product(range(5), repeat=2):
        expected = 0 if 4 in (k, other) else 8 * UNITS[(k - other) % 4][0]
        assert euler(forms[k], forms[other]) == expected
    for twist in (0, 1):
        corners = [(k, (twist - k) % 4) for k in PHASES]
        vertices = (
            corners + [(k, 4) for k in PHASES] + [(4, k) for k in PHASES] + [(4, 4)]
        )
        chars = [cross(forms[a], forms[b]) for a, b in vertices]
        total = {}
        # Independent target in the sixteen real differential generators.
        det = {}
        for w in product((0, 1), repeat=4):
            coeff = UNITS[(sum(w) + twist) % 4][0]
            add(det, tensor([target("diagonal")[i] for i in w]), coeff)
        for i, ch in enumerate(chars):
            add(total, ch)
            if i in (3, 12):
                assert total == add({0: 1024 if i == 3 else 1153}, det, 2)
        for i, j in product(range(13), repeat=2):
            expected = 64 if i < 4 and j < 4 and (i - j) % 2 == 0 else 0
            assert euler(chars[i], chars[j], 65535) == expected
        assert euler(total, total, 65535) == 512

        def sl(a, b):
            return 32 * gaussian([UNITS[twist]] + [(a, b)] * 8)[0]

        delta = 625 * sl(1, 0) - sl(2, 1)
        assert delta == (36864, -10752)[twist]
        print(
            "phase",
            twist,
            "corner rank 1024, glued rank 1153, chi(End) 512, Delta",
            delta,
        )
        graph = {}
        for i, (a, b) in enumerate(vertices):
            for j, (c, d) in enumerate(vertices):
                if i == j:
                    continue
                routes = []
                if a == c:
                    routes.append(("Y", 1 if 4 in (b, d) else arrows[b, d]))
                if b == d:
                    routes.append(("X", 1 if 4 in (a, c) else arrows[a, c]))
                if routes:
                    [(axis, dim)] = routes
                    assert dim > 0
                    graph[i, j] = (axis, dim)
        for (i, j), (axis, _) in graph.items():
            assert graph[j, i][0] == axis
        assert len(graph) == 56 and sum(d for _, d in graph.values()) == 1600
        sources = {0, 1, 2, 3, 12}
        edges = [
            (i, j)
            for (i, j), (_, dim) in graph.items()
            if i in sources and j not in sources and dim == 1
        ]
        assert len(edges) == 16
        reached = {12}
        for _ in range(3):
            for i, j in edges:
                if i in reached or j in reached:
                    reached.update([i, j])
        assert len(reached) == 13
        print(
            "shared arrows",
            len(edges),
            "all directed off-vertex edges",
            len(graph),
            "total off-vertex Ext1 dimension",
            sum(d for _, d in graph.values()),
        )


def rank(columns):
    basis = {}
    for c in columns:
        c = dict(c)
        while c:
            i = min(c)
            if i not in basis:
                basis[i] = c
                break
            add(c, basis[i], -Fraction(c[i], basis[i][i]))
    return len(basis)


def replace(v, i, j):
    # dz, dw, dbar(z), dbar(w), four indices each. Replace generator i by j.
    new = {}
    for key, val in v.items():
        if i in key and j not in key:
            word = [j if x == i else x for x in key]
            sign = (-1) ** sum(x > y for t, x in enumerate(word) for y in word[t + 1 :])
            add(new, {tuple(sorted(word)): sign * val})
    return new


def periods():
    theta = {(j, 8 + j): 1 for j in range(8)}

    def deriv(v, p, q):
        return add(replace(v, p, q + 12), replace(v, q + 4, p + 8))

    edges = list(product(PHASES, repeat=2))
    off = [(p, q) for p, q in edges if p // 2 != q // 2]
    for sign in (1, -1):
        full = {tuple(range(4)) + tuple(range(12, 16)): 1, tuple(range(4, 12)): sign}
        for p, q in edges:
            assert not deriv(theta, p, q) and not deriv(full, p, q)
    # Overall phase scalar irrelevant. The two conjugate terms have disjoint supports.
    # Relative conjugate coefficients for any nonzero phase subset sum.
    # Linear independence only uses nonzero coefficients, so rescale
    # their disjoint row supports to test both real signs.
    for t, sign in product((0, 2), (1, -1)):
        omega = {(t, t + 1, t + 12, t + 13): 1, (t + 4, t + 5, t + 8, t + 9): sign}
        cols = [deriv(omega, p, q) for p, q in edges]
        assert [e for e, c in zip(edges, cols) if c] == off
        assert rank(cols) == 8
        assert rank([replace(omega, j, 16) for j in range(8)]) == 4
    print("contraction rank 4, mixed period rank 8, kernel exactly block diagonal")
    # Differences between P0 and P1 and between P3 and P4 in each factor.
    # Check on the actual real lattice, then compute all (0,2) variations.
    for k in PHASES:
        for j, (a, b) in enumerate(((0, 1), (3, 4))):
            d = add(line_ch(P[a], k), line_ch(P[b], k), -1)
            assert {m: c for m, c in d.items() if m.bit_count() == 2} == {
                3 << (4 * j): 1,
                12 << (4 * j): -1,
            }
    constraints = []
    for p, q in edges:
        v = {}
        for j in PHASES:
            h = {(j, j + 8): 1, (j + 4, j + 12): -1}
            v.update({(j, key): c for key, c in deriv(h, p, q).items()})
        constraints.append(v)
    assert rank(constraints) == 16
    print("persistent line differences impose rank 16 on the polarized Weil disk")


if __name__ == "__main__":
    product_character(factors())
    periods()
