"""Exact nonsplit rank-16 factors, cohomology and full character tests."""

from itertools import product, combinations_with_replacement
from fractions import Fraction
from verify_gluing import P, S, slot
from verify_matching import add, mul, scale, theta, weil, g, one, q, units
from verify_connected import divisor, flatten, variation, MIXED

if not __debug__:
    raise RuntimeError("Enable assertions")

PHASES = range(4)
IDX = range(16)
TOP = tuple(range(8))
X, Y = 0, 8


def ax(j, offset):
    return {j + offset: one}


def word(k, c):
    # Each divisor is a sum of signed powers of elliptic quotient lines.
    rows = []
    for item in S[:5] + P[:5]:
        terms = []
        for j in (0, 1):
            (a, b), power = slot(item, j, k)
            terms.append((power, {j: q(*a), j + 2: q(*b)}))
        rows.append(terms)
    for j, m in enumerate((1, 3)):
        rows.extend(
            [
                [(-1, {j: units[k] if j == 0 else one, j + 2: q(3, m)})],
                [(c - 2 - m, ax(j, 0))],
                [(c + 6 - m + m * m, ax(j, 2))],
            ]
        )
    return [add(*(scale(divisor(v), q(n)) for n, v in line)) for line in rows]


def char(ds):
    return add(
        {(): q(len(ds))}, *ds, *(scale(mul(d, d), g.qi_norm(1, 0, 2)) for d in ds)
    )


def adj(c):
    # Up arrows from negative singles to S and S to positive singles.
    # Numbers in this function are vertex indices, not exponents.
    edges = [(10, 0), (10, 4), (13, 2)]
    for j, (u, v) in enumerate(((c - 3, c + 6), (c - 5, c + 12))):
        for coord, n in enumerate((u, v)):
            idx = 11 + 3 * j + coord
            if n < 0:
                edges.append((idx, 2 * j + 1 - coord))
            else:
                edges.append((2 - 2 * j, idx))
    return edges


def matrix(d):
    return [[d.get((i, j + 4), g.Q0) for j in range(4)] for i in range(4)]


def signature(d):
    indices = []
    degree = 1
    m = matrix(d)
    for j in (0, 1):
        a, b = m[j][j], m[j + 2][j + 2]
        det = g.qsub(g.qmul(a, b), g.qmul(m[j][j + 2], m[j + 2][j]))
        assert det[1:] == (0, 1)
        val = det[0]
        tr = g.qadd(a, b)[0]
        degree *= abs(val)
        if val < 0:
            indices.extend([-1, 1])
        else:
            indices.extend([tr] * (2 if val else int(tr != 0)))
    return sum(t < 0 for t in indices), len(indices), degree


def edge(graph, x, y, basis):
    graph.setdefault(x, []).append((y, basis))
    graph.setdefault(y, []).append((x, basis))


def paths(graph, root):
    stack = [(root, [])]
    known = {}
    while stack:
        node, rows = stack.pop()
        if node in known:
            continue
        known[node] = rows
        stack.extend((n, rows + more) for n, more in graph[node] if n not in known)
    return known


def family(axis, tau=0):
    data = {}
    graph = {}
    full = matrix(theta(0))
    anchor = 11 if axis == X else 14
    for i in PHASES:
        c = ((24, -8) if axis == X else (4, 12))[i % 2]
        k = i if axis == X else (tau - i) % 4
        rows = word(k, c)
        assert char(rows) == add({(): q(16)}, scale(theta(0), q(c)), weil(0, k))
        for a, d in enumerate(rows):
            data[i, a] = d
        for a, b in adj(c):
            delta = add(rows[b], scale(rows[a], q(-1)))
            assert signature(delta)[:2] == (1, 3)
            edge(graph, (i, a), (i, b), matrix(delta))
        edge(graph, (-1, -1), (i, anchor), matrix(rows[anchor]))
    for node in data:
        if node not in paths(graph, (-1, -1)):
            edge(graph, (-1, -1), node, full)
    assert sum(map(len, graph.values())) == 2 * (len(graph) - 1)
    assert len(paths(graph, (-1, -1))) == len(graph)
    active = {}
    for x in data:
        twists = paths(graph, x)
        for y in data:
            if x == y:
                continue
            diff = add(data[y], scale(data[x], q(-1)))
            n, r, d = signature(diff)
            if r < 4 and g.rank_dense_qi(matrix(diff) + twists[y]) > r:
                continue
            active[x, y] = n, r, d
    dims = []
    for i in PHASES:
        c = ((24, -8) if axis == X else (4, 12))[i % 2]
        signs = {
            a: sum(matrix(data[i, a])[z][z][0] for z in PHASES) for a in range(10, 16)
        }
        neg = {a for a, n in signs.items() if n < 0}
        pos = {a for a, n in signs.items() if n > 0} | set(range(5, 10))
        assert len(neg) + len(pos) == 11
        links = set(adj(c))
        for a, b in links:
            assert (a in neg and b < 5) or (a < 5 and b in pos)
            assert active[(i, a), (i, b)][:2] == (1, 3)
        for a, b in product(range(5), range(5, 10)):
            val = active.get(((i, a), (i, b)))
            if val and val[:2] == (1, 4):
                links.add((a, b))
        seen = {0}
        for _ in IDX:
            for a, b in links:
                if a in seen or b in seen:
                    seen.update((a, b))
        assert len(seen) == 16
        assert not any(((i, a), (i, b)) in active for a, b in product(neg, pos))
        for j in PHASES:
            # Adjacent Hom only through one selected quotient and subline.
            pairs = {
                (a, b): v for ((k, a), (m, b)), v in active.items() if k == i and m == j
            }
            hom = {(a, b) for (a, b), v in pairs.items() if v[0] == 0}
            forward = (i - j) % 2 and anchor in neg
            assert hom == ({(anchor, anchor)} if forward else set())
            if forward:
                diff = add(data[j, anchor], scale(data[i, anchor], q(-1)))
                dim = 32 if axis == X else 8
                assert diff == {(axis // 8, 4 + axis // 8): q(dim)}
            # No outward low-degree groups from any of the five P lines.
            assert all(n >= 2 for (a, b), (n, r, d) in pairs.items() if 5 <= a < 10)
            if (i - j) % 2 and not forward:
                assert not any(a in neg and 5 <= b < 10 for a, b in pairs)
                dims.append(
                    sum(
                        d
                        for (a, b), (n, r, d) in pairs.items()
                        if a < 5 and 5 <= b < 10 and n == 1 and r == 4
                    )
                )
    assert dims == [28] * 4
    print(
        "axis",
        axis,
        "shift",
        tau,
        "connected diagrams 4, forward Hom",
        32 if axis == X else 8,
        "reverse Ext1 at least",
        min(dims),
    )
    return [char([data[i, a] for a in IDX]) for i in PHASES]


def persistence(tau):
    # Products of distinguished P sublines in corner zero.
    xs = word(0, 24)[5:10]
    ys = word(tau, 4)[5:10]
    directions = MIXED + [
        (i, Y + j) for i, j in product(PHASES, repeat=2) if i // 2 == j // 2
    ]
    constraints = []
    for e in directions:
        col = {}
        for i, (a, b) in enumerate(product(xs, ys)):
            for key, v in variation(add(a, translate(b)), {e: one}).items():
                col[(i,) + key] = v
        constraints.append(col)
    assert g.rank_sparse_cols_qi(constraints) == 16
    print("phase", tau, "persistent product-line period rank 16")


def dual(f):
    return {k: g.qmul(q((-1) ** (len(k) // 2)), v) for k, v in f.items()}


def translate(f):
    return {tuple(h + Y for h in w): v for w, v in f.items()}


def rr(xs, ys, tau):
    corners = [mul(x, translate(y)) for x, y in zip(xs, ys)]
    det = {
        (0, 1, 6, 7, 8, 9, 14, 15): g.qmul(q(16), units[tau]),
        (2, 3, 4, 5, 10, 11, 12, 13): g.qmul(q(16), units[-tau]),
    }
    assert add(*corners) == add(
        {(): q(1024)}, scale(add(theta(X), theta(Y)), q(512)), det
    )
    for seq in (xs, ys):
        for i, j in product(PHASES, repeat=2):
            h = mul(dual(seq[i]), seq[j])
            assert h.get(TOP, g.Q0) == q(8 * units[(i - j) % 4][0])
            assert not any(len(k) == 6 for k in h)
    # Mixed determinants at every corner. All possible Hom/Ext returns
    # are supported in the single coordinate (v_X0,v_Y1).
    plane = {(4, 13): one}
    for corner in corners:
        h = {k: c for k, c in corner.items() if len(k) == 2}
        columns = [variation(h, {e: one}) for e in MIXED]
        assert g.rank_sparse_cols_qi(columns + [plane]) == 9
    print("phase", tau, "all adjacent Euler pairings 0, joint period/return rank 9")


def flow(cs, period, d):
    # This is a trace relaxation. There are no actual Hom or Ext inputs here.
    target = [variation(c, period) for c in cs]
    assert not add(*target)
    assert all(flatten(t) == 2 * d for t in target)
    edges = {}
    for i, j in product((0, 2), (1, 3)):
        assert flatten(add(target[i], target[j])) == 4 * d
        edges[i, j] = scale(
            add(
                target[i],
                scale(target[j], q(-1)),
                scale(add(target[1], target[3]), g.qi_norm(1, 0, 2)),
            ),
            g.qi_norm(1, 0, 2),
        )
    for i in (0, 2):
        assert add(edges[i, 1], edges[i, 3]) == target[i]
    for j in (1, 3):
        assert not add(edges[0, j], edges[2, j], target[j])
    return tuple(flatten(v) for v in edges.values())


def equality():
    # Equality subspace in the Hermitian bound, tested on the two signs of W_0.
    # A,D traceless, C=[[a,b],[-s*conj(b),s*conj(a)]].

    for phase, sign in enumerate(units):
        basis = []
        for i in (0, 2):
            basis.append({(i, 4 + i): one, (i + 1, 5 + i): q(-1)})
            for t in units[:2]:
                basis.append({(i, 5 + i): t, (i + 1, 4 + i): g.qconj(t)})
        for t in units[:2]:
            for a, b in ((t, g.Q0), (g.Q0, t)):
                c = {}
                for i, j, v in (
                    (0, 2, a),
                    (0, 3, b),
                    (1, 2, g.qmul(g.qneg(sign), g.qconj(b))),
                    (1, 3, g.qmul(sign, g.qconj(a))),
                ):
                    if v != g.Q0:
                        c[i, 4 + j] = v
                        c[j, 4 + i] = g.qconj(v)
                basis.append(c)
        assert len(basis) == 10
        # Verify the equality condition, including the phase convention.
        zw = mul({(0, 4): one, (1, 5): one}, {(2, 6): one, (3, 7): one})
        for a, b in combinations_with_replacement(basis, 2):
            assert not mul(mul(a, b), add(weil(X, phase), scale(zw, q(2))))
        for a, b, c in combinations_with_replacement(basis, 3):
            assert not mul(mul(a, b), mul(c, theta(X)))

        # Independent direct expansion of exp(-theta/4) ch(B).
        t = theta(X)
        h = add({(): q(16)}, scale(t, q(4)), weil(X, phase))
        x = Fraction(-1, 4)
        exp = add(
            {(): one},
            scale(t, q(x)),
            scale(mul(t, t), q(x * x / 2)),
            scale(mul(mul(t, t), t), q(x**3 / 6)),
        )
        assert mul(mul(h, exp), t).get(TOP) == q(2)
    print(
        "equality: 220 cubic coefficients per phase vanish; required centred integral 2"
    )


if __name__ == "__main__":
    equality()
    xs = family(X)
    for tau in (0, 1):
        ys = family(Y, tau)
        rr(xs, ys, tau)
        persistence(tau)
        cs = [mul(x, translate(y)) for x, y in zip(xs, ys)]
        single = set(flow(cs, {e: one}, 1) for e in MIXED)
        generic = flow(cs, {e: q(i + 1, i * i - 3) for i, e in enumerate(MIXED)}, 4)
        assert single == {(4,) * 4} and generic == (16,) * 4
        print("formal trace flow ranks", sorted(single), generic)
