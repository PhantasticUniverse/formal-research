"""One swapped w coordinate. Ranks of the first and higher trace tests."""

from itertools import combinations
from verify_matching import add, deriv, mul, one, q, weil
from verify_coupling import DISK, V, T, Z, W, RANK, UNIT, exp, part, times
from verify_crossed import relabel, target, columns

if not __debug__:
    raise RuntimeError("Enable assertions")

P = range(4)
SPLIT = (
    ((0, 1, 2, 3), (8, 9, 10, 11)),
    ((0, 1, 2, 11), (8, 9, 10, 3)),
    ((0, 1, 10, 11), (8, 9, 2, 3)),
)
L = [set((a, b) for f in split for a in f[:2] for b in f[2:]) for split in SPLIT]
ADJ = ((0, 1), (1, 2))


def mon(*ii):
    term = UNIT
    for t in ii:
        term = mul(term, {(t,): one})
    return term


def ker(edges):
    for s in (1, 2):
        universe = [mon(i, *v) for i in Z + W for v in combinations(V, s + 1)]
        polar = [mul(T, mon(*v)) for v in combinations(V, s)]
        extra = []
        for i in Z + W:
            neighbors = {j + 4 for pair in edges if i in pair for j in pair if j != i}
            extra += [mon(i, *v) for v in combinations(V, s + 1) if neighbors <= set(v)]
        if s == 2:
            # Delete the two common neighbors of both z halves.
            shared = sorted(i for i in W if sum(i in edge for edge in edges) == 4)
            left = [i for i in W if (0, i) in edges and i not in shared]
            assert len(left) == 1 and len(shared) == 2
            extra.append(
                mul(
                    add(*(mon(i, i + 4) for i in [0, 1] + left)),
                    mon(*(i + 4 for i in shared)),
                )
            )
        joint = [
            {(e, w): z for e in edges for w, z in deriv(h, e).items()} for h in universe
        ]
        test = polar + extra
        assert all(not deriv(h, e) for h in test for e in edges)
        assert RANK(test) == len(test) == (10 if s == 1 else 45)
        assert RANK(joint) == len(universe) - len(test)
        print(
            "H1", s + 1, "kernel", len(test), "polar", len(polar), "extra", len(extra)
        )


def corner(i, k, tau, compensate=True):
    a, b = SPLIT[i]
    shift = 2 if compensate and i == 1 else 0
    return relabel(weil(0, k), a), relabel(weil(0, tau + shift - k), b)


def second(h, tests, inputs=DISK):
    return [
        {(e, w): v for e in tests for w, v in deriv(deriv(h, d), e).items()}
        for d in inputs
    ]


def stack(*tables):
    return [
        {(j, key): v for j, col in enumerate(cols) for key, v in col.items()}
        for cols in zip(*tables)
    ]


def check():
    for i, j in ADJ:
        union = L[i] | L[j]
        assert len(union) == 12 and len(L[i] & L[j]) == 4
        ker(sorted(union))
    assert len(set.union(*L)) == 16 and not set.intersection(*L)
    for tau in (0, 1):
        for i in range(3):
            pairs = [corner(i, k, tau) for k in P]
            assert add(*(mul(a, b) for a, b in pairs)) == times(target(tau), 2)
        for i, j in ADJ:
            union = sorted(L[i] | L[j])
            tests = []
            for s, t in ((i, j), (j, i)):
                new = sorted(L[t] - L[s])
                for k in P:
                    a, b = corner(s, k, tau)
                    low = add(a, b)
                    high = mul(a, b)
                    assert RANK(columns([low], new)) == 4
                    assert all(
                        not deriv(deriv(f, d), e)
                        for f in (a, b)
                        for d in new
                        for e in union
                    )
                    assert RANK(second(low, union)) == 4
                    assert RANK(second(high, union, new)) == 4
                    assert RANK(second(high, union)) == 8
                    # A test in each off-block matrix suffices, including rank one.
                    for d in new:
                        assert deriv(deriv(high, d), d)
                        assert RANK(second(high, [d])) == 4
                    # Polar terms at a chosen quotient vertex.
                    xa, xb = [add(*(mon(h, h + 4) for h in f)) for f in SPLIT[s]]
                    corrected = mul(
                        add({(): q(16)}, times(a, 8), times(exp(times(xa, -2)), -1)),
                        add({(): q(16)}, times(b, 8), times(exp(times(xb, -2)), -1)),
                    )
                    correction = add(part(corrected, 2), times(low, -120))
                    assert all(
                        deriv(deriv(correction, d), e)
                        == times(mul(deriv(xa, d), deriv(xa, e)), -128)
                        for d in new
                        for e in new
                    )
                    assert RANK(second(part(corrected, 2), union)) == 8
                tests.append(second(high, union))
            assert RANK(stack(*tests)) == 12
            assert (
                RANK(
                    stack(
                        *[second(mul(*corner(s, 0, tau)), union, union) for s in (i, j)]
                    )
                )
                == 8
            )
        # Endpoints of the chain see both other splittings.
        endpoints = [
            second(mul(*corner(s, 0, tau)), sorted(L[s] | L[1])) for s in (0, 2)
        ]
        assert RANK(stack(*endpoints)) == 16
        print("phase", tau, "first test 4, fourth character 8, pair 12, chain 16")


if __name__ == "__main__":
    check()
