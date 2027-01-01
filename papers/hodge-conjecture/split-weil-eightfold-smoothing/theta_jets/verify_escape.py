"""Permutation-equivariant simultaneous quadratic test for the nine-section subsystem."""

from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product

import verify_blocks as A
import verify_crossing as C
from verify_blocks import add, allcols, group_of, target
from verify_crossing import Y2, G, apply, mul, sections, term

N = 4
PERMS = list(permutations(range(N)))
edges = list(product(range(N), repeat=2))


def pe(e, p):
    return tuple(p[i] for i in e)


def pc(c, p):
    t = [None] * N
    for i in range(N):
        t[p[i]] = c[i]
    return tuple(t)


def pp(pair, p):
    return tuple(sorted(pe(e, p) for e in pair))


def data():
    signs, S = sections(N)
    S[-1] = {
        tuple(((a[0] + 1, a[1]), (b[0] + 1, b[1])) for a, b in c): v
        for c, v in S[-1].items()
    }
    return signs, S


signs, S = data()
pairs = sorted(
    set(
        min(pp(pair, p) for p in PERMS)
        for pair in combinations_with_replacement(edges, 2)
    )
)


@lru_cache(None)
def pk(k, p):
    if k == 8:
        return k, 1
    r = pc(signs[k], p)
    return signs.index(tuple(v * r[0] for v in r)), r[0]


@lru_cache(None)
def equiv(k, e, c):
    names = set()
    for p in PERMS:
        j, s = pk(k, p)
        names.add(((j, pe(e, p), pc(c, p)), s))
    key, s = min(names)
    return key, 0 if (key, -s) in names else s


@lru_cache(None)
def choices(k, e):
    return [
        (c, *equiv(k, e, c)) for c in allcols(5, target(group_of(next(iter(S[k]))), *e))
    ]


def project(k, v):
    # Walsh equations and the odd equation, applied to one residual at a time
    out = {}
    if k == 8:
        return {(0, i): 16 * x for i, x in mul(v, [{(0, 1): 1}] * 4).items()}
    for mask in [3, 5, 6, 7]:
        u = 1
        for i in range(3):
            if mask >> i & 1:
                u *= signs[k][i + 1]
        add(out, {(mask, i): x for i, x in v.items()}, u)
    for i in range(N):
        t = mul(v, [A.times(G if j == i else Y2, {(2, 0): 1}) for j in range(N)])
        add(out, {(0, i): x for i, x in t.items()}, -signs[k][i])
    return out


def test():
    C.D = 5
    assert len(pairs) == 11
    assert len({pp(m, p) for m in pairs for p in PERMS}) == 136
    first = {}
    rhs = {}

    def put(name, group, u, s=1):
        if s:
            add(first.setdefault(name, {}), {(group, j): x for j, x in u.items()}, s)

    for e in ((0, 0), (0, 1)):
        for k, f in enumerate(S):
            name = (e, k)
            rhs.update({(name, j): x for j, x in apply(f, e).items()})
            for c, tag, s in choices(k, e):
                put(tag, name, term(c, ()), s)
    second = {}
    for pair in pairs:
        e, h = pair
        for k, f in enumerate(S):
            add(rhs, {(pair, j): v for j, v in project(k, apply(f, e, h)).items()})
            for a, b in [(e, h), (h, e)]:
                for c, tag, s in choices(k, a):
                    if s:
                        put(tag, pair, project(k, term(c, (b,))), s)
            g = target(target(group_of(next(iter(f))), *e), *h)
            for c in allcols(5, g):
                second[k, pair, c] = {
                    (pair, j): v for j, v in project(k, term(c, ())).items()
                }
    cols = list(second.values()) + list(first.values())
    print(
        "paired directions",
        len(pairs),
        "orbits, first unknowns",
        len(first),
        "second",
        len(second),
        "RHS terms",
        len(rhs),
        flush=True,
    )
    assert (len(first), len(second)) == (205, 2498)
    solution = C.solve(cols, rhs)
    print("joint solution", solution is not None, flush=True)
    assert solution is not None
    assert A.combine(cols, solution) == rhs
    keys = list(first)
    f1 = {}
    for i, name in enumerate(keys):
        f1[name] = solution.get(i + len(second), 0)
    f2 = {}
    for i, (k, pair, c) in enumerate(second):
        if i in solution:
            f2.setdefault((k, pair), {})[c] = -solution[i]
    b1 = {
        (k, e): {
            c: s * f1.get(tag, 0) for c, tag, s in choices(k, e) if s * f1.get(tag, 0)
        }
        for k in range(9)
        for e in edges
    }
    b2 = {}
    for pair in combinations_with_replacement(edges, 2):
        rep, p = min((pp(pair, p), p) for p in PERMS)
        inv = tuple(p.index(j) for j in range(N))
        for k in range(9):
            j, s = pk(k, p)
            b2[k, pair] = {pc(c, inv): s * v for c, v in f2.get((j, rep), {}).items()}
    verify(b1, b2)
    return b1, b2


def verify(f1, f2):
    C.D = 5
    assert len(f1) == 144 and len(f2) == 1224
    for (k, e), u in f1.items():
        g = target(group_of(next(iter(S[k]))), *e)
        assert set(u) <= set(allcols(5, g))
        assert apply(u) == apply(S[k], e)
    for e, h in combinations_with_replacement(edges, 2):
        rs = []
        for k, f in enumerate(S):
            g = target(target(group_of(next(iter(f))), *e), *h)
            assert set(f2[k, (e, h)]) <= set(allcols(5, g))
            r = apply(f, e, h)
            add(r, apply(f1[k, e], h), -1)
            add(r, apply(f1[k, h], e), -1)
            add(r, apply(f2[k, (e, h)]))
            rs.append(r)
        for mask in [3, 5, 6, 7]:
            acc = {}
            for k, t in enumerate(signs):
                s = 1
                for i in range(3):
                    if mask >> i & 1:
                        s *= t[i + 1]
                add(acc, rs[k], s)
            assert not acc
        alt = mul(rs[8], [{(0, 1): 1}] * 4)
        direct = {}
        for i in range(4):
            avg = {}
            for k, t in enumerate(signs):
                add(avg, rs[k], t[i])
            add(direct, mul(avg, [G if j == i else Y2 for j in range(4)]))
        assert not add(mul(direct, [{(2, 0): 1}] * 4), alt, -16)
    print(
        "verified 144 first and 1224 second coefficient restrictions, nonzero terms",
        sum(map(len, f1.values())),
        sum(map(len, f2.values())),
    )


if __name__ == "__main__":
    test()
