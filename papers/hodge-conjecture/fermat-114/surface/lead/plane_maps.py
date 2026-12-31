"""Necessary tests for degree <= 8 plane parametrizations of the quotient.

Pass 0, 1 or 2 to restrict the search to one packet. See PLANE_MAPS.md.
"""

if not __debug__:
    raise RuntimeError("Assertions required")
from itertools import combinations, product


def allrows(a, e):
    out = []
    for k in range(1, 5):
        for J in combinations(range(6), k):
            for b in product(range(1, e + 1), repeat=k):
                if sum(b[j] * a[i] for j, i in enumerate(J)) % 114 == 0:
                    v = [0] * 6
                    for i, x in zip(J, b):
                        v[i] = x
                    out.append(tuple(v))
    return sorted(out, key=lambda v: (sum(v), v))


words = [(1, 7, 78, 79, 86, 91), (1, 13, 43, 72, 103, 110), (1, 13, 43, 80, 102, 103)]


def search(a, e):
    rows = allrows(a, e)

    def dfs(h, j, ls):
        if not any(h):
            yield ls
            return
        if j >= len(rows):
            return
        for k in range(j, len(rows)):
            r = rows[k]
            if sum(r) * max(1, 6 - len(ls)) > sum(h):
                break
            if all(x >= y for x, y in zip(h, r)):
                yield from dfs(tuple(x - y for x, y in zip(h, r)), k, ls + [r])

    yield from dfs((e,) * 6, 0, [])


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


def point(rows, I, tangent):
    # A tangent is a pair of indices. Index zero is the conic if present.
    cols = list(zip(*(rows[i] for i in I)))
    weights = [sum(c) for c in cols]
    front = [c for c, w in zip(cols, weights) if w == min(weights)]
    if len(front) < 2:
        return False
    groups = [(j,) for j in range(len(I)) if I[j] not in tangent]
    if tangent:
        groups.append(tuple(I.index(i) for i in tangent))
    # Initial binary forms must cancel, also at each tangent direction.
    for group in groups:
        v = [sum(c[j] for j in group) for c in front]
        if v.count(min(v)) < 2:
            return False
    if len(groups) == 2:
        exps = [sum(c[j] for j in groups[0]) for c in front]
        if any(exps.count(x) == 1 for x in exps):
            return False
    # Restrict the identity to each individual smooth component.
    for j, i in enumerate(I):
        v = [
            sum(c) + sum(c[I.index(k)] for k in tangent if i in tangent)
            for c in cols
            if c[j] == 0
        ]
        if v.count(min(v)) < 2:
            return False
    return True


def possible(R, conic=False):
    n = len(R)
    pairs = list(combinations(range(n), 2))
    initial = tuple(2 if conic and i == 0 else 1 for i, j in pairs)
    options = [[] for _ in pairs]
    for k in range(2, n + int(conic)):
        for I in combinations(range(n), k):
            ids = [j for j, (x, y) in enumerate(pairs) if x in I and y in I]
            tangents = [()] + ([(0, x) for x in I[1:]] if conic and I[0] == 0 else [])
            for t in tangents:
                if point(R, I, t):
                    delta = [(j, 1 + int(pairs[j] == t)) for j in ids]
                    for j in ids:
                        options[j].append(delta)

    def cover(left):
        if not any(left):
            return True
        j = min((j for j, q in enumerate(left) if q), key=lambda j: len(options[j]))
        for delta in options[j]:
            if all(left[i] >= d for i, d in delta):
                rem = list(left)
                for i, d in delta:
                    rem[i] -= d
                if cover(rem):
                    return True
        return False

    return cover(initial)


def run(e, i):
    total = repeat = lines = conics = 0
    for R in search(words[i], e):
        if len(set(R)) < 6 or not rank6(R):
            continue
        total += 1
        if possible(R):
            print("line candidate", R, flush=True)
            lines += 1
        if len(set(R)) < len(R):
            repeat += 1
            assert len(R) == 7 and len(set(R)) == 6
            double = next(r for r in R if R.count(r) == 2)
            if possible([double] + [r for r in R if r != double], True):
                print("conic candidate", R, flush=True)
                conics += 1
    expected = {
        7: [(534, 0), (883, 0), (253, 0)],
        8: [(18676, 1757), (22640, 1443), (11100, 977)],
    }
    assert (total, repeat) == expected.get(e, [(0, 0)] * 3)[i]
    assert lines == conics == 0
    print(e, i, total, repeat, lines, conics, flush=True)


if __name__ == "__main__":
    import sys

    print("degree packet rank_six repeated line_survivors conic_survivors")
    for e in range(1, 9):
        for i in [int(sys.argv[1])] if len(sys.argv) > 1 else range(3):
            run(e, i)
