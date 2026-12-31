"""Necessary conditions on simultaneous divisor orders for a full lift."""

from itertools import combinations, product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")
words = [(1, 7, 78, 79, 86, 91), (1, 13, 43, 72, 103, 110), (1, 13, 43, 80, 102, 103)]
pairs = list(combinations(range(6), 2))
triples = list(combinations(range(6), 3))
nums = [[pairs.index(x) for x in combinations(t, 2)] for t in triples]


def setup(a, e, lower):
    lim = e - (lower + e - 1) // e
    pool = []
    for k in range(1, 4):
        for I in combinations(range(6), k):
            for v in product(range(1, e + 1), repeat=k):
                if sum(q > lim for q in v) > 1:
                    continue
                if sum(a[j] * x for x, j in zip(v, I)) % 114:
                    continue
                r = [0] * 6
                for j, x in zip(I, v):
                    r[j] = x
                r = tuple(r)
                cost = tuple(min(r[i], r[j]) for i, j in pairs)
                pool.append((r, cost))
    return sorted(pool, key=lambda t: (-sum(t[0]), t))


def solve(a, e, lower):
    pool = setup(a, e, lower)
    # A bit per row allows the recursion to intersect the six
    # capacity constraints before branching. Bit 0 is the first row.
    fits = [
        [
            sum(1 << i for i, (r, c) in enumerate(pool) if r[j] <= t)
            for t in range(e + 1)
        ]
        for j in range(6)
    ]
    all_rows = (1 << len(pool)) - 1
    groups = [all_rows ^ f[0] for f in fits]
    lim = e - (lower + e - 1) // e

    def dfs(h, budget, ls, col=-1, start=0):
        if not any(h):
            if len(ls) >= 6 and rank6(ls):
                yield ls, budget
            return
        ids = all_rows
        for fit, x in zip(fits, h):
            ids &= fit[x]
        if col < 0 or not h[col]:
            col = min(
                (i for i in range(6) if h[i]),
                key=lambda i: (ids & groups[i]).bit_count(),
            )
            start = 0
        ids &= groups[col] & (-1 << start)
        while ids:
            bit = ids & -ids
            k = bit.bit_length() - 1
            ids ^= bit
            r, c = pool[k]
            b = tuple(x + y for x, y in zip(budget, c))
            if max(b) > lim:
                continue
            N = [e - max(b[u], b[v], b[w]) for u, v, w in nums]
            if any(x * y < lower for x, y in zip(N[:10], reversed(N))):
                continue
            yield from dfs(tuple(x - y for x, y in zip(h, r)), b, ls + [r], col, k)

    yield from dfs((e,) * 6, (0,) * 15, [])


def rank6(rows):
    a = list(map(list, rows))
    for j in range(6):
        k = next((k for k in range(j, len(a)) if a[k][j]), None)
        if k is None:
            return False
        a[j], a[k] = a[k], a[j]
        for k in range(j + 1, len(a)):
            if a[k][j]:
                u, v = a[j][j], a[k][j]
                a[k] = [u * w - v * z for w, z in zip(a[k], a[j])]
    return True


def move(rows, p, q, e, n):
    l = e - sum(min(r[:3]) for r in rows)
    if l * l < e * n or l < n:
        return False
    # Enumerate the base points with one vanishing opposite coordinate.
    pts = (
        {
            j
            for r in rows
            for j in range(3)
            if r[3 + j] and sum(x > 0 for x in r[:3]) == 2
        }
        if l == e
        else set()
    )
    for k in range(min(l - n, 3) if l == e else 3, -1, -1):
        for ps in combinations(range(3), k):
            if pts <= set(ps) and feas(rows, p, q, l, n, ps):
                return True
    return False


def feas(rows, p, q, l, n, ps):
    used = 0
    for i in range(3):
        # Subset sums, with mandatory entries where the curve avoids the base.
        vals = {0}
        for r in rows:
            if not r[i] or sum(r[:3]) != r[i]:
                continue
            take = {u + r[i] for u in vals}
            if sum(x > 0 for x in r[3:]) >= 2 or any(
                r[3 + j] and j not in ps for j in range(3)
            ):
                vals = take
            else:
                vals |= take
        # Complete the sum using exceptional contributions of least cost.
        cost = [0 if k in vals else l + 1 for k in range(n + 1)]
        lim = l - n - used
        if lim > 0 and cost[n] > 0:
            for k, f in increments(sum(p), p[i], tuple(q[j] for j in ps), l, n):
                if f <= lim:
                    for u in range(k, n + 1):
                        cost[u] = min(cost[u], cost[u - k] + f)
        used += cost[n]
        if used > l - n:
            return False
    return True


@lru_cache(maxsize=None)
def increments(total, slot, opposite, l, n):
    rhs = {0} | {q * y % 114 for q in opposite for y in range(1, l + 1)}
    options = []
    for k in range(1, n + 1):
        for f in range(1, l - n + 1):
            if (total * f + slot * k) % 114 in rhs:
                options.append((k, f))
                break
    return tuple(options)


def allsplit(a, e, lower, R, b):
    N = [e - max(b[u], b[v], b[w]) for u, v, w in nums]
    for z in sorted(range(10), key=lambda z: N[z] * N[-1 - z]):
        for j in [z, 19 - z]:
            I = triples[j]
            J = triples[19 - j]
            cols = I + J
            rows = [tuple(r[i] for i in cols) for r in R]
            p = tuple(a[i] for i in I)
            q = tuple(-a[i] for i in J)
            v = next(
                (
                    n
                    for n in range(N[j], (lower - 1) // N[19 - j], -1)
                    if move(rows, p, q, e, n)
                ),
                0,
            )
            if v == 0:
                return False
            N[j] = v
    return N


def run(i, e, lower):
    count = 0
    for R, b in solve(words[i], e, lower):
        count += 1
        yes = allsplit(words[i], e, lower, R, b)
        if yes:
            print("example", i, e, lower, count, yes, R, flush=True)
            return True
    print("excluded", i, e, lower, count, flush=True)
    return False


if __name__ == "__main__":
    for lower, degrees in ((83, range(10, 15)), (160, range(13, 18))):
        for e in degrees:
            for i in range(3):
                assert not run(i, e, lower)
