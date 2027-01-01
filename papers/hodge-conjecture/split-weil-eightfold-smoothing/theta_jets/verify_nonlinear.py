"""Exact cubic tests, including first-order freedom and a mixed-character control."""

from collections import Counter
from fractions import Fraction as Q

import verify_blocks as A
import verify_crossing as C
import verify_cubic as J
import verify_escape as E
from verify_cubic import (
    Y,
    add,
    allcols,
    apply,
    clear,
    group_of,
    make,
    multiply,
    one,
    target,
    third,
    velocity,
)
from verify_slices import red

star = ((0, 1), (0, 2), (0, 3))
repeat = ((0, 1), (0, 1), (0, 2))


def system(t):
    """All homogeneous lower-jet variations with the natural rotation characters."""
    ee = sorted(set(t))
    ps = sorted({t[:j] + t[j + 1 :] for j in range(3)})

    cols = {}

    def put(key, p, k, v):
        add(cols.setdefault(key, {}), {(p, j): a for j, a in E.project(k, v).items()})

    for p in ps:
        e, h = p
        for k, f in enumerate(E.S):
            g = group_of(next(iter(f)))
            for c in allcols(5, target(target(g, *e), *h)):
                put((2, k, p, c), p, k, C.term(c, ()))
    for p in ps:
        e, h = p
        for k, f in enumerate(E.S):
            for a, b in ((e, h), (h, e)):
                g = target(group_of(next(iter(f))), *a)
                for i, fn in enumerate(red(g)[1]):
                    put((1, k, a, i), p, k, {j: -x for j, x in apply(fn, [b]).items()})
    names = list(cols)
    ker = A.kernel(A.transpose(list(cols.values())), len(cols))
    print("variables, free", Counter(n[0] for n in names), len(ker), flush=True)
    assert len(ker) == (381 if t == star else 380)
    delta = []
    for w in ker:
        assert not A.combine(list(cols.values()), w)
        U = {(k, e): {} for k in range(9) for e in ee}
        V = {(k, p): {} for k in range(9) for p in ps}
        for i, x in w.items():
            stage, k, label, c = names[i]
            if stage == 2:
                V[k, label][c] = x
            else:
                g = target(group_of(next(iter(E.S[k]))), *label)
                add(U[k, label], red(g)[1][c], x)
        N = {}
        for p in ps:
            v = [{} for j in range(4)]
            for k, s in enumerate(E.signs):
                e, h = p
                r = apply(V[k, p])
                add(r, apply(U[k, e], [h]), -1)
                add(r, apply(U[k, h], [e]), -1)
                for j in range(4):
                    add(v[j], r, -s[j])
            N[p] = [
                C.mul(a, [one if i == j else Y for j in range(4)])
                for i, a in enumerate(v)
            ]
        delta.append((U, V, N))
    print(
        "U,N",
        sum(any(u.values()) for u, _, _ in delta),
        sum(any(any(a) for a in n.values()) for _, _, n in delta),
        flush=True,
    )
    return delta


def ints(v, scale=32):
    a = {k: int(x * scale) for k, x in v.items()}
    assert all(x * scale == a[k] for k, x in v.items())
    return a


def run(sol, t):
    U, V, N = sol
    d = system(t)
    delta = []
    for a, b, n in d:
        du = {}
        for (k, e), f in a.items():
            if f:
                for i in range(4):
                    v = apply(f, (), i)
                    if v:
                        du.setdefault((e, i), []).append((k, v))
        delta.append((a, b, n, du))
    c, r, w = third(sol, t)

    def project(r):
        return [(k, v) for k, v in enumerate(r) if v]

    def pairings():
        for j, e in enumerate(t):
            yield e, t[:j] + t[j + 1 :]

    D = {
        (e, i): project(
            [
                ints(add(apply(f, [e], i), apply(U[k, e], (), i), -1), 1)
                for k, f in enumerate(E.S)
            ]
        )
        for e in set(t)
        for i in range(4)
    }
    N0 = {p: [ints(v) for v in N[p]] for e, p in pairings()}

    def term(v, g, h, sign):
        if not g or not h:
            return
        for k, row in h:
            a = {}
            multiply(a, g, row)
            add(v, E.project(k, a), sign)

    def lin(a, b, n, du):
        out = {}
        for e, p in pairings():
            for k in range(9):
                z = add(apply(b[k, p], [e]), apply(a[k, e], p), -1)
                if z:
                    add(out, E.project(k, clear(z)), 32)
            for i in range(4):
                term(out, n[p][i], D[e, i], 1)
                term(out, N0[p][i], du.get((e, i)), -1)
        return out

    def q(v, n, du):
        for e, p in pairings():
            for i in range(4):
                term(v, n[p][i], du.get((e, i)), -1)

    r = ints(r)
    c = [ints(v, 1) for v in c]

    linear = [lin(*z) for z in delta]
    print("linear", len(linear), flush=True)
    piv = {}
    for v in c + linear:
        A.insert(v, piv)
    print("rk", len(piv), "out?", len(A.eliminate(r, piv)), flush=True)
    if t == repeat:
        w = C.solve(c + linear, r)
        assert w is not None
        u = {k: dict(z) for k, z in U.items()}
        b = {k: dict(z) for k, z in V.items()}
        for i, x in w.items():
            if i < len(c):
                continue
            a, v, _ = d[i - len(c)]
            for key, z in a.items():
                add(u[key], z, -x)
            for key, z in v.items():
                add(b[key], z, -x)
        assert U == u
        E.verify(u, b)
        n = {p: velocity(u, b, p) for p in set(p for _, p in pairings())}
        for p in n:
            e, h = p
            for k, f in enumerate(E.S):
                a = apply(f, p)
                add(a, apply(u[k, e], [h]), -1)
                add(a, apply(u[k, h], [e]), -1)
                add(a, apply(b[k, p]))
                a = clear(a)
                for i in range(4):
                    multiply(a, n[p][i], apply(f, (), i))
                assert not a
        print("Replaying repaired repeat")
        assert third((u, b, n), t)[2] is not None
        return
    assert A.eliminate(r, piv) and len(piv) == 139
    # Polarize all remaining quadratic monomials. Only indices with
    # nonzero first derivatives can give a nonzero product. For the
    # others, include the reverse mixed term when the partner is active.
    quadr = []
    for i, (a, b, n, du) in enumerate(delta):
        if not du:
            continue
        for j, (_, _, m, dv) in enumerate(delta):
            if j > i and dv:
                continue
            v = {}
            q(v, m, du)
            if i != j:
                q(v, n, dv)
            if v and A.insert(v, piv):
                quadr.append(v)
    print(
        "independent quadratic",
        len(quadr),
        "rk",
        len(piv),
        "out?",
        len(A.eliminate(r, piv)),
        flush=True,
    )
    assert len(quadr) == 289 and len(piv) == 428 and A.eliminate(r, piv)
    return J.reject(c + linear + quadr, r)


def shift(g, delta, s=1):
    return tuple(((x + s * a) % 4, (y + s * b) % 4) for (x, y), (a, b) in zip(g, delta))


def test(delta, k, e):
    g = shift(target(group_of(next(iter(E.S[k]))), *e), delta, -1)
    a = A.stats(5, g, 0, True)
    if len(a) != 3:
        return []
    cc, _, v = a
    return [{cc[i]: x for i, x in w.items()} for w in v]


def velocities(delta, p):
    cols = {}

    for k, f in enumerate(E.S):
        g = shift(target(target(group_of(next(iter(f))), *p[0]), *p[1]), delta)
        piv = {}
        for c in allcols(5, g):
            v = C.term(c, ())
            if A.insert(v, piv):
                cols[k, c] = E.project(k, v)
    out = []
    for w in A.kernel(A.transpose(list(cols.values())), len(cols)):
        assert not A.combine(list(cols.values()), w)
        v = [{} for i in range(4)]
        for j, x in w.items():
            k, c = list(cols)[j]
            if k < 8:
                for i in range(4):
                    add(v[i], C.term(c, ()), -x * E.signs[k][i])
        out.append(
            [
                C.mul(a, [one if i == j else Y for j in range(4)])
                for i, a in enumerate(v)
            ]
        )
    return out


def mixed(sol, new):
    # Shift b_0 by +1 on the 23 pair and by -1 in the 01 correction.
    # Their product belongs to the original character. Linear terms
    # are in the two other characters and cannot enter its pairing.
    cols, r, _ = third(sol, star)
    first = J.reject(cols, r)
    fixed = J.fix(sol, [star])
    old = {key: v for (tag, key), v in fixed.items() if tag == star}
    L = [first, old, new]

    def values(z):
        return {
            i: sum(a * ell.get(j, 0) for j, a in z.items()) for i, ell in enumerate(L)
        }

    goal = values(r)
    assert goal == {0: 1, 1: 1, 2: Q(1, 32)}
    d = [(0, 1)] + [(0, 0)] * 3
    n = velocities(d, star[1:])[5]  # scaled by 32
    # Solve for a small combination of opposite-mode first corrections.
    changes = []
    targets = []
    for k in range(9):
        for f in test(d, k, star[0]):
            z = {}
            for j in range(4):
                multiply(z, n[j], apply(f, (), j))
            y = E.project(k, z)
            if any(values(y).values()):
                changes.append((k, f))
                targets.append(y)
    w = C.solve([values(y) for y in targets], {j: 32 * x for j, x in goal.items()})
    assert w is not None
    by_row = [{} for f in E.S]
    for i, x in w.items():
        k, f = changes[i]
        add(by_row[k], f, x)
    # Reconstruct and verify all changes to the first heat correction.
    out = {}
    for k, f in enumerate(by_row):
        if not f:
            continue
        assert not apply(f)
        for edge in J.edges:
            u = C.order1(f, edge)
            assert apply(u) == apply(f, [edge])
        z = {}
        for j in range(4):
            multiply(z, n[j], apply(f, (), j))
        add(out, E.project(k, z))
    updated = add(dict(r), out, -Q(1, 32))
    print("mixed-mode pairings", values(updated), "coefficients", sorted(w.values()))
    assert not any(values(updated).values())
    assert C.solve(cols, updated) is None
    J.reject(cols, updated)
    print("The three selected tests vanish, another cubic row still fails.")


if __name__ == "__main__":
    base = make()
    run(base, repeat)
    certificate = run(base, star)
    mixed(base, certificate)
