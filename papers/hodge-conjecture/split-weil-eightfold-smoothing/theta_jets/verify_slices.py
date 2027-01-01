"""Restriction of the full lift space and exact tests for adding a section to the fixed jet."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import lcm

import verify_blocks as A
import verify_crossing as C
import verify_escape as E
from verify_blocks import add, allcols, group_of, target, tensor
from verify_cubic import apply, clear, edges, make, multiply, pairs

K = {((2, 0), C.ONE): 1, (C.ONE, (2, 0)): -1}


def reducev(v, piv):
    # Linear reduction without rescaling individual columns.
    for j in sorted(piv):
        if j in v:
            add(v, piv[j], -Q(v[j], piv[j][j]))
    return v


def rest(d, c, q, t):
    if sum(A.val(a, t)[0] for a in c[q]):
        return {}
    return {tuple(c[j] for j in range(len(c)) if j != q): 1}


def test(d):
    A.DEG = d
    piv = [{}, {}]
    for g, _ in A.groups(4):
        if not any((2 * b - s) % 4 == 0 for s, b in g):
            continue
        a = A.stats(d, g, 0, True)
        if len(a) != 3:
            continue
        cols, _, b = a
        for q in range(4):
            for t in range(2):
                z = [rest(d, c, q, t) for c in cols]
                if not any(z):
                    continue
                for v in b:
                    r = A.combine(z, v)
                    if not r:
                        continue
                    for perm in permutations(range(3)):
                        A.insert(
                            {tuple(c[j] for j in perm): x for c, x in r.items()}, piv[t]
                        )
    print(d, list(map(len, piv)), flush=True)
    return piv


@lru_cache(5000)
def red(g):
    cc = allcols(5, g)
    co = [C.term(c, ()) for c in cc]
    piv = {}
    for v in co:
        A.insert(clear(v), piv)
    return piv, [
        {cc[i]: x for i, x in w.items()} for w in A.kernel(A.transpose(co), len(cc))
    ]


def check(g, fs, N, mix=pairs, witness=False):
    # Eliminate all kernel freedoms of first-order corrections before projecting to the central variables.
    cs = len(fs)
    first = {(i, e): C.order1(f, e) for i, f in enumerate(fs) for e in edges}
    dc = [[apply(f, (), i) for i in range(4)] for f in fs]
    knobs = {e: red(target(g, *e))[1] for e in edges}
    names = [(e, k) for e in edges for k in range(len(knobs[e]))]
    col = {j: i for i, j in enumerate(names)}
    piv = {}
    for pair in mix:
        e, h = pair
        im = red(target(target(g, *e), *h))[0]
        rows = {}

        def put(i, v):
            for j, x in reducev(v, im).items():
                rows.setdefault(j, {})[i] = x

        for i, f in enumerate(fs):
            r = apply(f, pair)
            add(r, apply(first[i, e], (h,)), -1)
            add(r, apply(first[i, h], (e,)), -1)
            r = clear(r)
            for j in range(4):
                multiply(r, N[pair][j], dc[i][j])
            put(len(names) + i, r)
        for a, b in set([(e, h), (h, e)]):
            for k, fn in enumerate(knobs[a]):
                v = clear(apply(fn, [b]))
                put(col[a, k], {j: x * (2 if e == h else 1) for j, x in v.items()})
        for r in rows.values():
            den = lcm(*(z.denominator for z in r.values()))
            A.insert({j: int(x * den) for j, x in r.items()}, piv)
        if all(len(names) + i in piv for i in range(cs)):
            return [], pair
    if witness:
        assert cs == 1
        back = {len(names): Q(1)}
        for j, row in sorted(piv.items(), reverse=True):
            assert j < len(names)
            back[j] = -sum(x * back.get(i, 0) for i, x in row.items()) / Q(row[j])
        for j, (e, k) in enumerate(names):
            add(first[0, e], knobs[e][k], -back.get(j, 0))
        f = fs[0]
        for e in edges:
            assert apply(first[0, e]) == apply(f, [e])
        for e, h in mix:
            r = apply(f, (e, h))
            add(r, apply(first[0, e], (h,)), -1)
            add(r, apply(first[0, h], (e,)), -1)
            cc = allcols(5, target(target(g, *e), *h))
            vs = [C.term(c, ()) for c in cc]
            w = C.solve(vs, r)
            assert w is not None and A.combine(vs, w) == r
    rows = [
        {i - len(names): x for i, x in v.items()}
        for j, v in piv.items()
        if j >= len(names)
    ]
    result = A.kernel(rows, cs)
    assert len(result) == cs - len(rows)
    return result, None


def odd():
    seen = set()
    for g, _ in A.groups(4):
        if not all(s % 2 for s, k in g):
            continue
        a = A.stats(5, g, 1, True)
        if len(a) != 3:
            continue
        cols, _, v = a
        if not v:
            continue
        z = [A.spot(c) for c in cols]
        fs = [
            A.combine(v, k)
            for k in A.kernel(A.transpose([A.combine(z, r) for r in v]), len(v))
        ]
        if not fs:
            continue
        for p in permutations(range(4)):
            pc = [tuple(c[i] for i in p) for c in cols]
            h = A.group_of(pc[0])
            if h in seen:
                continue
            seen.add(h)
            yield h, [{pc[i]: x for i, x in r.items()} for r in fs]


def hybrid(f, q, free, t):
    # derivatives at q, free slot unrestricted, other two identity
    out = {}
    for c, a in f.items():
        b, d = zip(*(A.val(b, t) for b in c[q]))
        if sum(b) != 1:
            continue
        r = tensor(
            A.pair(x, y, 5, False, False)
            for i, (x, y) in enumerate(c)
            if i not in (q, free)
        )
        add(out, {(b, c[free], k): x for k, x in r.items()}, a * d[0] * d[1])
    return out


def test_odd(N):
    tot = sur = ng = 0
    survivors = []
    for g, fs in odd():
        tot += len(fs)
        sol, m = check(g, fs, N)
        sur += len(sol)
        for u in sol:
            f = A.combine(fs, u)
            survivors.append(f)
            for q, r in permutations(range(4), 2):
                for t in range(2):
                    if hybrid(f, q, r, t):
                        ng += 1
            print("survivor", g, ng, flush=True)
    assert (tot, sur, ng) == (280, 3, 0)
    print("odd dimension, compatible, nonzero hybrid tests", tot, sur, ng)


def scan(N, q, t):
    T = C.Y if t else (2, 0)
    ids = [i for i in range(4) if i != q]
    gs = set()
    for j in ids:
        for x, y in product(A.basis(5), repeat=2):
            g = group_of(
                tuple(
                    (T, T) if i == q else (x, y) if i == j else (C.ONE, C.ONE)
                    for i in range(4)
                )
            )
            gs.add(g)
    orig = {}
    new = {}
    mx = [
        ((q, i), (q, j)) for i, j in combinations_with_replacement(ids, 2) if i != j
    ] + [((i, q), (j, q)) for i, j in combinations_with_replacement(ids, 2) if i != j]
    # Only these six mixed derivatives are used for the upper bound.
    # Verify the velocity transport needed to use it for every collapsed slot.
    assert q == 0 and len(mx) == 6
    for j in range(4):
        p = (j,) + tuple(i for i in range(4) if i != j)
        for pair in mx:
            for i in range(4):
                assert N[E.pp(pair, p)][p[i]] == {
                    E.pc(k, p): a for k, a in N[pair][i].items()
                }
    for g in sorted(gs):
        cols, _, v = A.stats(5, g, 0, True)
        fs = [{cols[i]: x for i, x in u.items()} for u in v]
        rx = [rest(5, c, q, t) for c in cols]
        rst = [A.combine(rx, u) for u in v]
        for u in rst:
            A.insert(u, orig)
        sol, m = check(g, fs, N, mx)
        for u in sol:
            A.insert(A.combine(rst, u), new)
    assert (len(orig), len(new)) == (73, 1)
    print("mark", t, "first and second upper bounds", len(orig), len(new), flush=True)
    return new


def verify_products(piv):
    # Compare subspaces, rather than just their dimensions.
    cols = []
    for j in range(3):
        for c in product(A.basis(5), repeat=2):
            v = tensor({c: 1} if i == j else K for i in range(3))
            cols.append(v)
            for im in piv:
                assert not A.eliminate(v.copy(), im)
    assert A.rank(cols) == 73 and [len(im) for im in piv] == [73, 73]
    # Restrict once more to every choice of a second collapsed mark.
    # These six additional conditions retain the coordinate tori.
    evaluations = []
    preserving = []
    for v in cols:
        row = {}
        for j, t in product(range(3), range(2)):
            for c, x in v.items():
                add(row, {(j, t, k): z for k, z in rest(5, c, j, t).items()}, x)
        evaluations.append(row)
        if not row:
            preserving.append(v)
    assert A.rank(evaluations) == 6 and A.rank(preserving) == 67
    assert all(
        not sum(A.val(a, t)[0] for a in (point, point))
        for t, point in enumerate([(2, 0), C.Y])
    )
    print("coordinate-torus constraints 6, retained dimension 67")
    # Each extension to the four slots is a double zero on every graph.
    # For all free monomials verify the only nonzero heat restrictions
    # by solving within their character block.
    for T in [C.Y, (2, 0)]:
        for c in product(A.basis(5), repeat=2):
            f = tensor([{(T, T): 1}, K, K, {c: 1}])
            assert not apply(f)
            for i in range(4):
                assert not apply(f, (), i)
            for e in edges:
                u = C.order1(f, e)
                assert apply(u) == apply(f, [e])


def triple(q, t, upper):
    # Three graph factors make the gradient and every first heat restriction zero.
    T = C.Y if t else (2, 0)
    f = tensor({(T, T): 1} if i == q else K for i in range(4))
    r = tensor([K] * 3)
    assert not A.eliminate(r.copy(), upper)
    assert A.combine([rest(5, c, q, t) for c in f], dict(enumerate(f.values()))) == r
    g = group_of(next(iter(f)))
    assert all(group_of(c) == g for c in f)
    assert not apply(f)
    for i in range(4):
        assert not apply(f, (), i)
    for e in edges:
        assert not apply(f, [e])
    # Even with zero first heat, allow kernel-valued first corrections.
    sol, _ = check(g, [f], {pair: [{}] * 4 for pair in pairs}, witness=True)
    assert len(sol) == 1


def run():
    assert [len(im) for im in test(4)] == [0, 0]
    verify_products(test(5))
    N = make()[2]
    test_odd(N)
    for t in [0, 1]:
        im = scan(N, 0, t)
        for q in range(4):
            triple(q, t, im)
    print("three-factor lower bounds verified in all 136 pairs at both marks")


if __name__ == "__main__":
    run()
