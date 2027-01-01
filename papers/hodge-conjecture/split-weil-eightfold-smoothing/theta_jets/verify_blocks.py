"""Exact graph heat test on the square curve. No external packages."""

from collections import Counter, defaultdict
from functools import lru_cache as cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, gcd, prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def add(a, b, t=1):
    for k, x in b.items():
        y = a.get(k, 0) + x * t
        if y:
            a[k] = y
        else:
            a.pop(k, None)
    return a


def primitive(v):
    g = gcd(*v.values())
    return {k: x // g for k, x in v.items()} if g > 1 else v


# Exact row reduction with optional tags carried through each operation.
def eliminate(v, piv):
    while v:
        k = min(v)
        if k not in piv:
            break
        u = piv[k]
        a, b = v[k], u[k]
        g = gcd(a, b)
        v = add({j: x * (b // g) for j, x in v.items()}, u, -a // g)
    return primitive(v)


def insert(v, piv):
    r = eliminate(v, piv)
    if r:
        piv[min(r)] = r
    return bool(r)


def kernel(rows, n):
    piv = {}
    for row in rows:
        insert(row, piv)
    ans = []
    for i in range(n):
        if i in piv:
            continue
        v = {i: 1}
        for k in sorted(piv, reverse=True):
            a = sum(x * v.get(j, 0) for j, x in piv[k].items())
            if a:
                b = piv[k][k]
                g = gcd(a, b)
                v = {j: x * (b // g) for j, x in v.items()}
                v[k] = -a // g
        ans.append(primitive(v))
    return ans


def combine(cols, v):
    r = {}
    for i, t in v.items():
        add(r, cols[i], t)
    return r


def transpose(cols):
    rows = defaultdict(dict)
    for i, col in enumerate(cols):
        for k, x in col.items():
            rows[k][i] = x
    return list(rows.values())


def tensor(terms):
    return {
        tuple(j for j, x in t): prod(x for j, x in t)
        for t in product(*(f.items() for f in terms))
    }


def times(f, g):
    # y^2=x^3-x. Keys denote x^i y^j.
    r = {}
    for (i, j), a in f.items():
        for (k, idx), b in g.items():
            if j + idx == 2:
                add(r, {(i + k + 3, 0): 1, (i + k + 1, 0): -1}, a * b)
            else:
                add(r, {(i + k, j + idx): 1}, a * b)
    return r


def character(a):
    return (2 * a[0] + a[1]) % 4


def basis(d):
    # divisor (d-1)[0]+[h]
    return [(r, 0) for r in range((d - 1) // 2 + 1)] + [
        (r, 1) for r in range(-1, (d - 4) // 2 + 1)
    ]


def deriv(a, d):
    # twice the covariant derivative with h-weight 1/2
    r, j = a
    f = {(r - 1, 1): 4 * r} if not j else {(r + 2, 0): 4 * r + 6, (r, 0): -4 * r - 2}
    return add({k: x for k, x in f.items() if x}, times({(-1, 1): 1}, {a: 1}), 2 - d)


@cache(None)
def slot(d, s, k):
    return tuple(
        (a, b)
        for a in basis(d)
        for b in basis(d)
        if (character(a) + character(b)) % 4 == s and character(b) == k
    )


@cache(None)
def pair(a, b, d, u, v):
    return times(deriv(a, d) if u else {a: 1}, deriv(b, d) if v else {b: 1})


def restrict(c, d, p=-1, q=-1):
    return tensor(pair(a, b, d, i == p, i == q) for i, (a, b) in enumerate(c))


def allcols(d, group):
    return [
        c
        for j in range(4)
        for c in product(*(slot(d, s, (b + j) % 4) for s, b in group))
    ]


def group_of(c):
    k = character(c[0][1])
    return tuple(
        ((character(a) + character(b)) % 4, (character(b) - k) % 4) for a, b in c
    )


def target(group, p, q):
    return tuple(
        ((s - (i == p) - (i == q)) % 4, (b - (i == q)) % 4)
        for i, (s, b) in enumerate(group)
    )


@cache(512)
def image(d, group):
    piv = {}
    for c in allcols(d, group):
        insert(restrict(c, d), piv)
    return piv


def obstructions(d, group, cols, base, p, q):
    im = image(d, target(group, p, q))
    heat = [restrict(c, d, p, q) for c in cols]
    # Reduce the columns jointly without rescaling individual residuals.
    # Annihilate the image by a left-nullspace computation.
    coord = sorted(set().union(*(u.keys() for u in list(im.values()) + heat)))
    idx = {k: i for i, k in enumerate(coord)}
    null = kernel([{idx[j]: x for j, x in r.items()} for r in im.values()], len(coord))
    h = [combine(heat, v) for v in base]
    for functional in null:
        row = {
            i: sum(v.get(coord[j], 0) * a for j, a in functional.items())
            for i, v in enumerate(h)
        }
        if any(row.values()):
            yield {i: x for i, x in row.items() if x}


def rank(cols):
    p = {}
    for v in cols:
        insert(v, p)
    return len(p)


def stats(d, group, canonical=0, details=False):
    n = len(group)
    cols = allcols(d, group)
    if not cols:
        return (0,) * 5
    rr = [restrict(c, d) for c in cols]
    if canonical:
        ids = {c: i for i, c in enumerate(cols)}
        base = []
        for i, c in enumerate(cols):
            if all((character(b) - character(a)) % 4 == canonical for a, b in c):
                j = ids[tuple((b, a) for a, b in c)]
                if canonical == 1 or i < j:
                    base.append({i: 1, j: -1})
    else:
        base = kernel(transpose(rr), len(cols))
    if not base:
        return len(cols), 0, 0, 0, 0
    assert all(not combine(rr, v) for v in base)
    minus = [
        {k: (-1) ** character(c[0][1]) * a for k, a in r.items()}
        for r, c in zip(rr, cols)
    ]
    sep = [combine(minus, v) for v in base]
    cond = []
    for p, q in product(range(n), repeat=2):
        cond.extend(obstructions(d, group, cols, base, p, q))
    lift = kernel(cond, len(base))
    if details:
        return cols, base, [combine(base, v) for v in lift]
    return (
        len(cols),
        len(base),
        rank(sep),
        len(lift),
        rank([combine(sep, v) for v in lift]),
    )


def groups(n):
    seen = set()
    for raw in combinations_with_replacement(range(16), n):
        if raw in seen:
            continue
        orbit = {
            tuple(sorted((x // 4) * 4 + (x + j) % 4 for x in raw)) for j in range(4)
        }
        seen.update(orbit)
        mult = sum(
            factorial(n) // prod(factorial(k) for k in Counter(t).values())
            for t in orbit
        )
        assert mult % 4 == 0
        yield tuple(divmod(i, 4) for i in raw), mult // 4


def run(d, n, can=0):
    out = [0] * 5
    for group, m in groups(n):
        if can and not any(
            all((2 * (b + j) - s) % 4 == can for s, b in group) for j in range(4)
        ):
            continue
        st = stats(d, group, can)
        out = [x + m * y for x, y in zip(out, st)]
    if not can:
        assert out[0] == d ** (2 * n)
    print("d,n,can", d, n, can, "block_cols,ker,sep,lift,lift_sep", out, flush=True)
    return tuple(out)


def val(a, at):
    i, j = a
    return (2 * i + j + 1 if at else DEG - 1 - 2 * i - 3 * j), (-1) ** (j + i * at)


def pole(c, p, q, r, at, xq, xr):
    # First derivative at the collapsed slot p of the w_q,w_r crossing term
    if not (c[q][1][1] and c[r][1][1]):
        return {}
    (i, j) = c[p]
    u, v = val(i, at)
    b, w = val(j, at)
    if u + b != 1:
        return {}
    t = v * w
    for k, x in [(q, xq), (r, xr)]:
        a, b = c[k]
        assert not a[1]
        t *= x ** (a[0] + b[0])
    f = tensor(
        pair(a, b, DEG, False, False)
        for k, (a, b) in enumerate(c)
        if k not in (p, q, r)
    )
    return {j: int(t * z) for j, z in f.items()}


def spot(c):
    out = {}
    for p in range(4):
        for q, r in combinations([k for k in range(4) if k != p], 2):
            for at, x, y in product((0, 1), (1, -1), (1, -1)):
                for j, t in pole(c, p, q, r, at, x, y).items():
                    out[p, q, r, at, x, y, j] = t
    return out


def tests(d):
    global DEG
    DEG = d
    total = Counter()
    for g, m in groups(4):
        if not all(s % 2 for s, k in g):
            continue
        a = stats(d, g, 1, True)
        if len(a) != 3:
            continue
        cols, k, b = a
        sep = [
            {j: (-1) ** character(c[0][1]) * v for j, v in restrict(c, d).items()}
            for c in cols
        ]
        sb = [combine(sep, r) for r in b]
        z = [spot(c) for c in cols]
        kill = kernel(transpose([combine(z, r) for r in b]), len(b))
        total.update(
            {
                "lift": m * len(b),
                "sep": m * rank(sb),
                "pass": m * len(kill),
                "pass_sep": m * rank([combine(sb, r) for r in kill]),
            }
        )
    print("crossing", d, dict(total))
    return total


def sample():
    p = 1009
    ys = {i * i % p: i for i in range(1, p)}
    return p, [(x, ys[(x**3 - x) % p]) for x in range(2, p) if (x**3 - x) % p in ys][:5]


def modrank(rows, p):
    piv = {}
    for v in rows:
        row = [x % p for x in v]
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in piv:
                piv[j] = [(x * pow(row[j], -1, p)) % p for x in row]
                break
            row = [(x - y * row[j]) % p for x, y in zip(row, piv[j])]
    return len(piv)


def jets(c, pr, pts):
    def ev(a, k):
        x, y = pts[k]
        return pow(x, a[0], pr) * pow(y, a[1], pr) % pr

    def norm(a, k):
        return sum(ev(b, k) * t for b, t in deriv(a, DEG).items())

    z = [ev(a, k) * ev(b, k) for k, (a, b) in enumerate(c)]
    v = [prod(z[:k] + z[k + 1 :]) * ev(a, k) * norm(b, k) for k, (a, b) in enumerate(c)]
    # Slot 0 fixed, 1 free, others on the identity graphs
    f = ev(c[1][0], 1) * ev(c[1][1], 4) * prod(z[2:])
    for at in (0, 1):
        i, a = val(c[0][0], at)
        j, b = val(c[0][1], at)
        v.extend([f * a * b * int((i, j) == ij) for ij in [(1, 0), (0, 1)]])
    return {k: x % pr for k, x in enumerate(v) if x % pr}


def jac(d, can):
    global DEG
    DEG = d
    rows = [[], []]
    p, points = sample()
    seen = set()
    for g, _ in groups(4):
        if not any(all((2 * (b + j) - s) % 4 == can for s, b in g) for j in range(4)):
            continue
        a = stats(d, g, can, True)
        if len(a) != 3:
            continue
        cols, _, v = a
        if not v:
            continue
        b = v
        if can == 1:
            z = [spot(c) for c in cols]
            b = [
                combine(v, k)
                for k in kernel(transpose([combine(z, r) for r in v]), len(v))
            ]
        for perm in permutations(range(4)):
            key = tuple(g[i] for i in perm)
            if key in seen:
                continue
            seen.add(key)
            jj = [jets(tuple(c[i] for i in perm), p, points) for c in cols]
            for idx, vv in enumerate([v, b]):
                for vec in vv:
                    x = combine(jj, vec)
                    rows[idx].append([x.get(i, 0) for i in range(8)])
    ans = [
        [modrank([r[a:b] for r in rr], p) for a, b in [(0, 4), (4, 6), (6, 8)]]
        for rr in rows
    ]
    print("Jacobian", d, can, ans)
    return ans


def check_support(d):
    global DEG
    DEG = d
    assert (
        sorted((d - 1 + character(a)) % 4 for a in basis(d))
        == {3: [0, 1, 2], 4: [0, 1, 2, 3], 5: [0, 0, 1, 2, 3]}[d]
    )
    # Both marked points have a unique nonvanishing eigenvector.
    for t in (0, 1):
        assert sum(val(a, t)[0] == 0 for a in basis(d)) == 1
    for a, b in product(basis(d), repeat=2):
        if character(a) == character(b):
            continue
        for t in (0, 1):
            assert val(a, t)[0] + val(b, t)[0] >= 1
    # The graph cancellation occurs termwise after the common swap.
    for k in (1, 2):
        for m in product(range(4), repeat=4):
            if sum(m) % 4 == 0:
                assert (k * sum(m)) % 4 == 0
            if sum(m) % 4 == 2:
                assert (k * sum(m)) % 4 == (2 if k == 1 else 0)


if __name__ == "__main__":
    for d in (3, 4, 5):
        check_support(d)
        assert (
            run(d, 2)
            == {
                3: (81, 6, 4, 3, 1),
                4: (256, 66, 34, 58, 26),
                5: (625, 289, 112, 269, 96),
            }[d]
        )
        assert (
            run(d, 4)
            == {
                3: (6561, 24, 16, 9, 1),
                4: (65536, 3600, 1552, 2416, 368),
                5: (390625, 121057, 29440, 75216, 9167),
            }[d]
        )
        assert (
            run(d, 4, 1)[1:]
            == {3: (16, 16, 1, 1), 4: (256, 248, 32, 24), 5: (1296, 1168, 351, 223)}[d]
        )
        assert (
            run(d, 4, 2)[1:]
            == {3: (8, 0, 8, 0), 4: (128, 0, 128, 0), 5: (648, 0, 648, 0)}[d]
        )
        c = tests(d)
        assert (
            tuple(c[k] for k in ("lift", "sep", "pass", "pass_sep"))
            == {3: (1, 1, 0, 0), 4: (32, 24, 16, 8), 5: (351, 223, 280, 152)}[d]
        )
        assert (
            jac(d, 1)
            == {
                3: [[1, 0, 1], [0, 0, 0]],
                4: [[4, 1, 1], [4, 0, 0]],
                5: [[4, 2, 2], [4, 2, 2]],
            }[d]
        )
        assert jac(d, 2) == [[4, 0, 0], [4, 0, 0]]
