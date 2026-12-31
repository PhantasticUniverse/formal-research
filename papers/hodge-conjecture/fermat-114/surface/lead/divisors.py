"""Base point and moving divisor test for DIVISORS.md. Standard library."""

from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Keep assertions enabled")

P = (1, 13, 43)
Q = [(23, 12, 22), (42, 11, 4), (34, 12, 11)]
pairs = list(combinations(range(3), 2)) + list(combinations(range(3, 6), 2))


def rows(e, q, du, dv):
    weights = P + tuple(-x for x in q)
    capacity = (e,) * 6 + (du,) * 3 + (dv,) * 3
    for size in (1, 2, 3):
        for subset in combinations(range(6), size):
            for values in product(range(1, e + 1), repeat=size):
                v = [0] * 6
                for i, a in zip(subset, values):
                    v[i] = a
                if sum(x * y for x, y in zip(v, weights)) % 114:
                    continue
                r = tuple(v) + tuple(min(v[i], v[j]) for i, j in pairs)
                if all(a <= b for a, b in zip(r, capacity)):
                    yield r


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
        cost = [0 if k in vals else 99 for k in range(n + 1)]
        lim = l - n - used
        if lim > 0 and cost[n] > 0:
            for k in range(1, n + 1):
                for f in range(1, min(2, lim) + 1):
                    if (57 * f + p[i] * k) % 114 == 0 or any(
                        (57 * f + p[i] * k - q[j] * y) % 114 == 0
                        for j in ps
                        for y in range(1, l + 1)
                    ):
                        for u in range(k, n + 1):
                            cost[u] = min(cost[u], cost[u - k] + f)
        used += cost[n]
        if used > l - n:
            return False
    return True


def both(R, p, q, e, lo, b):
    S = [r[3:] + r[:3] for r in R]
    for u in range((lo + e - 1) // e, e - max(b[:3]) + 1):
        if move(R, p, q, e, u):
            for v in range((lo + u - 1) // u, e - max(b[3:]) + 1):
                if move(S, q, p, e, v):
                    return (u, v)
    return False


def maybe(e, q, lower):
    d = e - (lower + e - 1) // e
    pool = sorted(rows(e, q, d, d), key=lambda r: (-sum(r[:6]), r))
    groups = [[i for i, r in enumerate(pool) if r[a]] for a in range(6)]

    def dfs(h, budget, ls, col=-1, start=0):
        if not any(h):
            if len(ls) >= 6 and rank6(ls) and (t := both(ls, P, q, e, lower, budget)):
                return (t, ls, budget)
            return
        if col < 0 or not h[col]:
            # Exhaust this column with nondecreasing row indices before switching.
            col = min((i for i in range(6) if h[i]), key=lambda i: len(groups[i]))
            start = 0
        for k in groups[col]:
            if k < start:
                continue
            r = pool[k]
            if any(x < y for x, y in zip(h, r)):
                continue
            b = tuple(x + y for x, y in zip(budget, r[6:]))
            if (e - max(b[:3])) * (e - max(b[3:])) < lower:
                continue
            yes = dfs(tuple(x - y for x, y in zip(h, r)), b, ls + [r[:6]], col, k)
            if yes:
                return yes

    return dfs((e,) * 6, (0,) * 6, [])


for e, lower in [(7, 48), (8, 48), (9, 48), (13, 160), (14, 160)]:
    for i, q in enumerate(Q):
        assert maybe(e, q, lower) is None, (e, i)
    print("degree", e, "product at least", lower, "all three excluded")
for e, lower in [(10, 48), (15, 160)]:
    for i, q in enumerate(Q):
        result = maybe(e, q, lower)
        assert result is not None
        print("arithmetic control only", e, i, "degrees", result[0], "rows", result[1])
