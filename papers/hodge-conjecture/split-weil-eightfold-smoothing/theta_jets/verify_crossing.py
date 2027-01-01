"""Test simultaneous second-order identities on graph germs in degrees 3 through 5."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement, product

import verify_blocks as A
from verify_blocks import (
    add,
    allcols,
    combine,
    group_of,
    kernel,
    target,
    tensor,
    times,
    transpose,
)

ONE = (0, 0)
X = (1, 0)
Y = (-1, 1)
G = {X: 1, (-1, 0): 1}
Y2 = times({Y: 1}, {Y: 1})


D = 3


def jet(a, order):
    # derivative (scaled by 2)^order at a single point in an exponential gauge
    if order == 0:
        return {a: 1}
    if order == 1:
        return A.deriv(a, D)
    assert order == 2
    r = {}
    for k, b in A.deriv(a, D).items():
        add(r, A.deriv(k, D), b)
    return add(r, times(Y2, {a: 1}), -2 * D)


def term(c, edges):
    return tensor(
        times(
            jet(a, sum(p == k for p, q in edges)), jet(b, sum(q == k for p, q in edges))
        )
        for k, (a, b) in enumerate(c)
    )


def apply(f, *edges):
    r = {}
    for c, u in f.items():
        add(r, term(c, edges), u)
    return r


def solve(cols, rhs):
    rows = transpose(cols + [rhs])
    from math import lcm

    rows = [
        {k: int(x * d) for k, x in row.items()}
        for row in rows
        for d in (lcm(*(a.denominator for a in row.values())),)
    ]
    piv = {}
    for row in rows:
        A.insert(row, piv)
        if len(cols) in piv:
            return None
    w = {}
    for i in sorted(piv, reverse=True):
        v = piv[i]
        b = v.get(len(cols), 0) - sum(x * w.get(j, 0) for j, x in v.items())
        if b:
            w[i] = Q(b, v[i])
    assert combine(cols, w) == rhs
    return w


def sections(n):
    signs = [(1,) + s for s in product((1, -1), repeat=n - 1)]
    c = [tuple((ONE, X) if s == 1 else (X, ONE) for s in row) for row in signs] + [
        ((ONE, Y),) * n
    ]
    return signs, [{t: 1, tuple((b, a) for a, b in t): -1} for t in c]


def order1(f, e):
    g = target(group_of(next(iter(f))), *e)
    c = allcols(D, g)
    h = apply(f, e)
    w = solve([term(t, ()) for t in c], h)
    assert w is not None
    return {c[k]: v for k, v in w.items()}


def mul(r, fac):
    s = {}
    for k, v in r.items():
        add(s, tensor(times({a: 1}, b) for a, b in zip(k, fac)), v)
    return s


def syzygy(res, signs):
    out = {}
    n = len(signs[0])
    # The even rows are linear functions of the signs precisely if their
    # Walsh coefficients of order >= 2 (excluding first fixed sign) vanish.
    for mask in range(1, 2 ** (n - 1)):
        if mask.bit_count() < 2:
            continue
        for row, r in zip(signs, res):
            t = 1
            for i in range(n - 1):
                if mask >> i & 1:
                    t *= row[i + 1]
            add(out, {(mask, k): v for k, v in r.items()}, t)
    # Match odd normal derivative against these same velocities
    if res[-1]:
        add(
            out,
            {(0, k): v for k, v in mul(res[-1], [{(0, 1): 1}] * n).items()},
            2 * len(signs),
        )
    for i in range(n):
        avg = {}
        for row, r in zip(signs, res):
            add(avg, r, row[i])
        if avg:
            v = mul(avg, [G if j == i else Y2 for j in range(n)])
            add(out, {(0, k): x for k, x in v.items()}, -1)
    return out


def system(d, n, mixed):
    """Common first-order freedoms, one second-order freedom per unordered pair."""
    global D
    D = d
    signs, S = sections(n)
    edges = sorted({e for pair in mixed for e in pair})
    first = {(k, e): order1(f, e) for k, f in enumerate(S) for e in edges}
    residual = {}
    variables = {}

    def attach(name, k, pair, u):
        a = [{} for f in S]
        a[k] = u
        add(
            variables.setdefault(name, {}),
            {(pair, i): v for i, v in syzygy(a, signs).items()},
        )

    for pair in mixed:
        e, h = pair
        base = []
        for k, f in enumerate(S):
            ge = group_of(next(iter(f)))
            u, v = first[k, e], first[k, h]
            base.append(add(add(apply(f, e, h), apply(u, h), -1), apply(v, e), -1))
            for c in allcols(d, target(target(ge, *e), *h)):
                attach((2, k, pair, c), k, pair, term(c, ()))
            for a, b in [(e, h), (h, e)]:
                cc = allcols(d, target(ge, *a))
                for w in kernel(transpose([term(c, ()) for c in cc]), len(cc)):
                    fn = tuple((cc[i], x) for i, x in sorted(w.items()))
                    attach((1, k, a, fn), k, pair, apply(dict(fn), b))
        residual.update({(pair, i): v for i, v in syzygy(base, signs).items()})
    keys = list(variables)
    cols = list(variables.values())
    assert all(x == int(x) for v in cols + [residual] for x in v.values())
    cols = [{j: int(x) for j, x in r.items()} for r in cols]
    residual = {j: int(x) for j, x in residual.items()}
    w = solve(cols, residual)
    rk = A.rank(cols)
    aug = A.rank(cols + [residual])
    print(
        "degree",
        d,
        "slots",
        n,
        "mixed pairs",
        len(mixed),
        "columns",
        len(cols),
        "ranks",
        rk,
        aug,
    )
    assert (rk == aug) == (w is not None)
    if len(mixed) == 1:
        assert (rk, aug) == {3: (5, 6), 4: (36, 37), 5: (148, 149)}[d]
    else:
        assert (rk, aug) == {2: (40, 40), 4: (84, 84)}[n]
    if w is None:
        # An independent certificate of nonmembership, using only the odd syzygy.
        order = sorted(k for k in set().union(residual, *cols) if k[1][0] == 0)
        forms = [{j: v[r] for j, r in enumerate(order) if r in v} for v in cols]
        for ell in kernel(forms, len(order)):
            gap = sum(x * residual.get(order[j], 0) for j, x in ell.items())
            if gap:
                assert all(
                    sum(x * v.get(order[j], 0) for j, x in ell.items()) == 0
                    for v in cols
                )
                assert abs(gap) == 256 * d * d
                print("dual certificate", len(ell), "terms, pairing", gap)
                print([(order[j][1][1], x) for j, x in sorted(ell.items())])
                return None
        raise AssertionError("expected odd-syzygy certificate")
    second = {(k, pair): {} for k in range(len(S)) for pair in mixed}
    for i, a in w.items():
        stage, k, b, f = keys[i]
        if stage == 1:
            add(first[k, b], dict(f), a)
        else:
            second[k, b][f] = -a
    for (k, e), v in first.items():
        assert apply(v) == apply(S[k], e)
    for e, h in mixed:
        acc = []
        for k, f in enumerate(S):
            r = add(apply(second[k, (e, h)]), apply(f, e, h))
            add(r, apply(first[k, e], h), -1)
            add(r, apply(first[k, h], e), -1)
            acc.append(r)
        assert not syzygy(acc, signs)
    return S, first, second


def run():
    for n in [2, 4]:
        edges = list(product(range(n), repeat=2))
        if n == 4:
            edges = [(i, (i + 1) % 4) for i in range(4)]
        mixed = list(combinations_with_replacement(edges, 2))
        assert system(3, n, mixed) is not None
    for d in [3, 4, 5]:
        for h in [(0, 2), (2, 1)]:
            assert system(d, 4, [((0, 1), h)]) is None


if __name__ == "__main__":
    run()
