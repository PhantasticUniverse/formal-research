"""Enumerate the cubic-line incidence group and test the branch partitions."""

from itertools import combinations


def pairing(x, y):
    return x[0] * y[0] - sum(a * b for a, b in zip(x[1:], y[1:]))


def compose(x, y):
    return tuple(x[j] for j in y)


def group(generators):
    todo = [tuple(range(27))]
    seen = set(todo)
    while todo:
        x = todo.pop()
        for s in generators:
            y = compose(x, s)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def cycles(x):
    left = set(range(len(x)))
    lengths = []
    while left:
        i = left.pop()
        j = x[i]
        n = 1
        while j != i:
            left.remove(j)
            n += 1
            j = x[j]
        lengths.append(n)
    return tuple(sorted(lengths))


def inv(x):
    y = [0] * len(x)
    for j, k in enumerate(x):
        y[k] = j
    return tuple(y)


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    six = range(6)
    E = [(0,) + tuple(int(i == j) for i in six) for j in six]
    F = [(1,) + tuple(-int(i in pair) for i in six) for pair in combinations(six, 2)]
    B = [(2,) + tuple(-int(i != j) for i in six) for j in six]
    lines = E + F + B
    # Every line is determined by its pairings with E_1 through E_6.
    assert len({tuple(pairing(v, w) for w in E) for v in lines}) == 27
    skew = {
        p for p in combinations(range(27), 2) if not pairing(*(lines[i] for i in p))
    }
    assert (
        sum(
            all(p in skew for p in combinations(t, 2))
            for t in combinations(range(27), 6)
        )
        == 72
    )
    roots = [tuple(a - b for a, b in zip(E[i], E[i + 1])) for i in range(5)]
    roots.append((1, -1, -1, -1, 0, 0, 0))

    def reflection(r):
        assert pairing(r, r) == -2
        return tuple(
            lines.index(tuple(a + pairing(v, r) * b for a, b in zip(v, r)))
            for v in lines
        )

    W = group(list(map(reflection, roots)))
    assert len(W) == 72 * 720 == 51840
    reflection_set = {x for x in W if cycles(x) == (1,) * 15 + (2,) * 6}
    t = reflection(roots[0])
    assert {compose(compose(g, t), inv(g)) for g in W} == reflection_set
    assert len(reflection_set) == 36 and all(
        reflection(r) in reflection_set for r in roots
    )
    print("group", len(W), "reflections", len(reflection_set))
    choices = {
        x
        for x in W
        if cycles(x) == (1, 2, 8, 8, 8) and cycles(compose(x, t)) == (9, 9, 9)
    }
    assert len(choices) == 1440
    print("pairs fixing one reflection", len(choices))
    g = min(choices)
    Z = [w for w in W if compose(t, w) == compose(w, t)]
    assert {compose(compose(w, g), inv(w)) for w in Z} == choices
    assert group([g, t]) == W
    print("one simultaneous conjugacy class; generators give full group")


if __name__ == "__main__":
    check()
