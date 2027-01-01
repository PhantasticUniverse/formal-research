"""Support checks for the shared-factor Yoneda and partial Atiyah tests."""

from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable assertions")

H = (0, 0)
labels = range(1, 5)
corners = [(i, i) for i in labels]
left = [(i, 0) for i in labels]
right = [(0, i) for i in labels]
vertices = [H] + left + right + corners


def mixed_walks():
    # Allow every horizontal and vertical Ext1, even between bridges.
    directed = [
        {
            (u, v)
            for u, v in product(vertices, repeat=2)
            if u != v and u[1 - k] == v[1 - k]
        }
        for k in (0, 1)
    ]
    assert all(len(a) == 28 for a in directed)
    pairs = [
        (x, y, z)
        for a, b in (directed, directed[::-1])
        for x, y in a
        for t, z in b
        if y == t
    ]
    assert len(pairs) == 104 and not any(x == z for x, y, z in pairs)
    print("ordered mixed two-step walks", len(pairs), "diagonal returns 0")


def phase_components():
    # Edge = potential opposite Hom and Ext1 on this factor.
    edges = list(combinations(range(4), 2))
    connected = paired = 0
    for flags in product((False, True), repeat=len(edges)):
        blocks = [{j} for j in range(4)]
        for (i, j), allowed in zip(edges, flags):
            if allowed:
                a = next(b for b in blocks if i in b)
                b = next(b for b in blocks if j in b)
                if a != b:
                    a.update(b)
                    blocks.remove(b)
        balanced = all((0 in b) == (2 in b) and (1 in b) == (3 in b) for b in blocks)
        if len(blocks) == 1:
            assert balanced
            connected += 1
        elif balanced:
            assert {e for e, ok in zip(edges, flags) if ok} == {(0, 2), (1, 3)}
            paired += 1
    assert (connected, paired) == (38, 1)
    print("phase graphs passing the necessary test", connected + paired, "of 64")


def test_colour(edges, k, label):
    # T_k uses diagonal terms on the non-hub factors and entries on
    # k-edges. Verify that differentiating colour label requires no
    # cancellation against any of the three other colours.
    support = {i: {(u, u) for u in vertices if u[k] == i} for i in labels}
    for x, y in edges:
        if x[k] != y[k]:
            assert min(x[k], y[k]) == 0
            support[max(x[k], y[k])].add((x, y))

    def differential(part):
        return (
            part
            | {(x, z) for x, y in part for t, z in edges if y == t}
            | {(x, z) for x, y in edges for t, z in part if y == t}
        )

    own = differential(support[label])
    others = differential(set.union(*(s for i, s in support.items() if i != label)))
    assert own.isdisjoint(others)


def spokes():
    # Bits permit no arrow, either orientation, or both. Corner edges
    # are left bidirectional, a superset for the support tests.
    rim = {
        (x, y)
        for x, y in product(corners, left + right)
        if x[0] == y[0] or x[1] == y[1]
    }
    rim |= {(v, u) for u, v in rim}
    assert len(rim) == 16
    missing = uniform = 0
    for states in product(range(4), repeat=8):
        ports = left + right
        into = {p for p, s in zip(ports, states) if s & 1}
        out = {p for p, s in zip(ports, states) if s & 2}
        if any(
            a[0] != b[0] and a[1] != b[1] and sum(a) != sum(b)
            for a, b in product(into, out)
        ):
            continue
        edges = rim | {(p, H) for p in into} | {(H, p) for p in out}
        if 0 in states:
            missing += 1
            j = states.index(0)
            test_colour(edges, j // 4, 1 + j % 4)
        else:
            uniform += 1
            assert not into or not out
            test_colour(edges, 0, 1)
    assert (missing, uniform) == (1223, 2)
    print(
        "spoke patterns surviving the cross-arm necessary test",
        missing + uniform,
        "missing a spoke",
        missing,
        "full",
        uniform,
    )


if __name__ == "__main__":
    mixed_walks()
    phase_components()
    spokes()
