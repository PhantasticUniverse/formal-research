from itertools import product

D = (19, 92, 40, 57)
CH = ((5, 1, 108), (25, 57, 32), (39, 109, 80), (43, 82, 103))
N = (21, 20, 24, 92, 57, 16, 19, 19, 19)
W = (152, 228, 114, 57, 114, 114, 114, 342, 108)
edges = {(3, 1), (3, 4), (1, 4), (1, 2), (4, 2)}


def get(n, w, free):
    opts = []
    for f, d in enumerate(D):
        opts.append(
            [(0, 0, 0)]
            + [
                (a, t, CH[f][a] * t)
                for a in range(3)
                for t in range(
                    1, min(d // n, w // CH[f][a], 1 if a == free[f] else 300) + 1
                )
            ]
        )
    for row in product(*opts):
        if sum(x[-1] for x in row) != w:
            continue
        ff = [i for i, (a, t, s) in enumerate(row) if t and a == free[i]]
        if len(ff) > 1:
            continue
        E = {
            (i + 1, j + 1)
            for i in ff
            for j, (a, t, s) in enumerate(row)
            if t and j != i
        }
        if E <= edges:
            v = tuple(t * n if a == b else 0 for a, t, s in row for b in range(3))
            yield (v, E, row)


def solve(free):
    opts = [list(get(n, w, free)) for n, w in zip(N, W)]
    if any(not o for o in opts):
        return
    order = sorted(range(9), key=lambda j: len(opts[j]))

    def recur(i, cap, ed, rows):
        if i == len(order):
            if any(cap) or ed != edges:
                return
            print(free)
            for k, r in enumerate(rows):
                print(N[k], W[k], r)
            return True
        k = order[i]
        for v, E, row in opts[k]:
            if all(x <= y for x, y in zip(v, cap)):
                rows[k] = row
                if recur(i + 1, tuple(y - x for x, y in zip(v, cap)), ed | E, rows):
                    return True

    return recur(0, tuple(y for y in D for _ in range(3)), set(), [None] * 9)


if __name__ == "__main__":
    assert solve((1, 1, 1, 1))
