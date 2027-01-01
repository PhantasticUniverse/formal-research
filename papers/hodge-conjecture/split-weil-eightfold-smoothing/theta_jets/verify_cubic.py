"""Cubic tests for fixed graph jets and a linear test allowing variable second coefficients."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement

import verify_blocks as A
import verify_crossing as C
import verify_escape as E
from verify_blocks import add, allcols, group_of, target, tensor, times

X = {(1, 0): 1}
Y = {(-1, 1): 1}
yy = {(0, 1): 1}
one = {(0, 0): 1}
edges = E.edges
pairs = list(combinations_with_replacement(edges, 2))
A.DEG = C.D = 5


def clear(v):
    return C.mul(v, [yy] * 4)


def jet(a, n):
    # In the frozen exponential gauge J_3=D(J_2)-4d Y^2 D.
    if n <= 2:
        return C.jet(a, n)
    assert n == 3
    t = {}
    for b, x in C.jet(a, 2).items():
        add(t, A.deriv(b, 5), x)
    return add(t, times(C.Y2, C.jet(a, 1)), -20)


def apply(f, ops=(), i=-1):
    t = {}
    for c, v in f.items():
        add(
            t,
            tensor(
                times(
                    jet(a, sum(e[0] == j for e in ops)),
                    jet(b, (i == j) + sum(e[1] == j for e in ops)),
                )
                for j, (a, b) in enumerate(c)
            ),
            v,
        )
    return t


@lru_cache(32768)
def tprod(a, b):
    return tensor(times({i: 1}, {j: 1}) for i, j in zip(a, b))


def multiply(out, f, g, s=1):
    for a, x in f.items():
        for b, y in g.items():
            add(out, tprod(a, b), s * x * y)


def velocity(b1, b2, pair):
    e, h = pair
    v = [{} for i in range(4)]
    for k, s in enumerate(E.signs):
        r = apply(E.S[k], pair)
        add(r, apply(b1[k, e], [h]), -1)
        add(r, apply(b1[k, h], [e]), -1)
        add(r, apply(b2[k, pair]))
        for j in range(4):
            add(v[j], r, -s[j] * Q(1, 32))
    return [C.mul(t, [one if i == j else Y for j in range(4)]) for i, t in enumerate(v)]


def make():
    # N is the common second normal derivative multiplied by (prod y)/2.
    # The remaining factor 2 comes from using scaled point derivatives.
    b1, b2 = E.test()
    N = {pair: velocity(b1, b2, pair) for pair in pairs}
    for pair in pairs:
        for k, f in enumerate(E.S):
            e, h = pair
            r = apply(f, pair)
            add(r, apply(b1[k, e], [h]), -1)
            add(r, apply(b1[k, h], [e]), -1)
            add(r, apply(b2[k, pair]))
            r = clear(r)
            for i in range(4):
                multiply(r, N[pair][i], apply(f, (), i))
            assert not r
    return b1, b2, N


def third(sol, triple):
    b1, b2, N = sol
    rhs = {}
    cols = []
    for k, f in enumerate(E.S):
        r = apply(f, triple)
        g = group_of(next(iter(f)))
        for j, e in enumerate(triple):
            pair = triple[:j] + triple[j + 1 :]
            g = target(g, *e)
            add(r, apply(b1[k, e], pair), -1)
            add(r, apply(b2[k, pair], [e]))
        r = clear(r)
        for j, e in enumerate(triple):
            pair = triple[:j] + triple[j + 1 :]
            for i in range(4):
                w = add(apply(f, [e], i), apply(b1[k, e], (), i), -1)
                multiply(r, N[pair][i], w)
        add(rhs, E.project(k, r))
        for c in allcols(5, g):
            cols.append(E.project(k, clear(C.term(c, ()))))
    w = C.solve(cols, rhs)
    print(
        "third",
        triple,
        "cols",
        len(cols),
        "rhs",
        len(rhs),
        "ok",
        w is not None,
        flush=True,
    )
    return cols, rhs, w


def reject(cols, rhs):
    # A rational row functional killing all proposed corrections with value 1 on rhs.
    rows = A.transpose(cols + [rhs])
    u = C.solve(rows, {len(cols): 1})
    assert u is not None and A.combine(rows, u) == {len(cols): 1}
    print("exact left certificate", len(u), "nonzero entries, pairing 1", flush=True)
    support = list(dict.fromkeys(k for v in cols + [rhs] for k in v))
    return {support[i]: x for i, x in u.items()}


def fix(sol, triples):
    b1, b2, N = sol
    cols = {}
    rhs = {}
    for t in triples:
        c, r, w = third(sol, t)

        def push(y, x):
            add(cols.setdefault(y, {}), {(t, j): a for j, a in x.items()})

        for i, v in enumerate(c):
            push((3, t, i), v)
        add(rhs, {(t, j): a for j, a in r.items()})
        for j, e in enumerate(t):
            pair = t[:j] + t[j + 1 :]
            proj = []
            for i in range(4):
                v = []
                for k, f in enumerate(E.S):
                    g = add(apply(f, [e], i), apply(b1[k, e], (), i), -1)
                    v.append(C.mul(g, [one if i == r else Y for r in range(4)]))
                proj.append(v)
            for k, f in enumerate(E.S):
                g = target(target(group_of(next(iter(f))), *pair[0]), *pair[1])
                for c0 in allcols(5, g):
                    name = (2, pair, k, c0)
                    v = C.term(c0, ())
                    if name not in cols:
                        cols[name] = {(pair, j): a for j, a in E.project(k, v).items()}
                    push(name, E.project(k, clear(C.term(c0, (e,)))))
                    if k == 8:
                        continue
                    for m in range(9):
                        a = {}
                        for i in range(4):
                            add(a, proj[i][m], -E.signs[k][i] * Q(1, 32))
                        r0 = {}
                        multiply(r0, v, a)
                        push(name, E.project(m, r0))
    print("columns", len(cols), "nonzero", sum(map(len, cols.values())), flush=True)

    assert len(cols) == 894
    return reject(list(cols.values()), rhs)


def run():
    sol = make()
    for row, expected in [
        ((1, 2, 12), True),
        ((1, 2, 3), False),
        ((1, 12, 23), True),
        ((1, 1, 2), False),
        ((1, 1, 1), True),
        ((0, 1, 2), True),
    ]:
        triple = tuple(sorted(divmod(i, 10) for i in row))
        cols, rhs, w = third(sol, triple)
        assert (w is not None) == expected
        if w is None:
            reject(cols, rhs)
        else:
            assert A.combine(cols, w) == rhs
    fix(sol, [((0, 1), (0, 2), (0, 3))])


if __name__ == "__main__":
    run()
