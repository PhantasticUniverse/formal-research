"""Real Clifford model, signed CM cycles and moment identities."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
import numpy as np
from exterior import clifford, units, add, form, wedge, rank

m, left, right = clifford()
e = units(4)
ri, rj, rk = right
omega_i, J, K = [np.kron(units(8), a) for a in left]
M = [np.kron(a, e) for a in m]


def sq(a):
    x = form(a)
    return wedge(x, x)


def squares(ms):
    return add(*[(1, sq(a)) for a in ms])


def elem(i):
    return units(32)[4 * i : 4 * i + 4, :]


def coordinates(s):
    return [sum((1 << (4 * i + j) for j in range(4))) for i in s]


def cycles(f):
    pts = {u: 1 for u in coordinates(range(8))}
    terms = [(72, pts)]
    graphs = 0
    for a, b in combinations(range(8), 2):
        for q in right:
            for t in (-1, 1):
                linear = t * q @ elem(a) - elem(b)
                # The square of the pulled-back product polarization is twice a fibre.
                terms.append((-1, sq(linear.T @ left[0] @ linear)))
                graphs += 1
    blocks = set()
    products = 0
    for u in m:
        pairs = [(a, b) for a, b in combinations(range(8), 2) if u[a, b]]
        assert len(pairs) == 4

        def divisor(pair, t):
            a, b = pair
            linear = -t * left[0] @ elem(a) - elem(b)
            return form(linear.T @ left[0] @ linear)

        for p, q in combinations(pairs, 2):
            blocks.add(tuple(sorted(p + q)))
            for s, t in product([-1, 1], repeat=2):
                terms.append((s * t * u[p] * u[q], wedge(divisor(p, s), divisor(q, t))))
                products += 4
    assert (
        len(blocks) == 14 and len({t for b in blocks for t in combinations(b, 3)}) == 56
    )
    assert graphs == 168 and products == 672
    assert add(*terms, (-2, f)) == {}
    print(
        "Steiner blocks",
        len(blocks),
        "signed cycle terms",
        len(pts) + graphs + products,
    )


def wick():
    nodes = [0, 75, 151, 228, 307, 390, 478, 574, 689]
    moments = [prod(range(1, 2 * k, 2)) * 100 ** (2 * k) for k in range(9)]
    weights = []
    for i in nodes:
        a = [Q(1)]
        for j in nodes:
            if i != j:
                a = [
                    (u - v * j * j) / (i * i - j * j) for u, v in zip([0] + a, a + [0])
                ]
        weights.append(sum(x * y for x, y in zip(a, moments)))
    assert all(x > 0 for x in weights)
    probs = {
        t * j: w / (2 if j else 1) for j, w in zip(nodes, weights) for t in (-1, 1)
    }
    assert all(
        sum(w * x**k for x, w in probs.items()) == (0 if k % 2 else moments[k // 2])
        for k in range(17)
    )
    print("quadrature nodes", len(probs), "smallest atom", float(min(probs.values())))


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    wick()
    omega = squares([omega_i, J, K])
    f = add((1, squares(M)), (-1, omega))
    skew, off, diag, arrows = [], [], [], []
    for i in range(8):
        for r in right:
            diag.append(elem(i).T @ r @ elem(i))
    arrows.extend(diag)
    for i, j in combinations(range(8), 2):
        for q in [e] + right:
            z = elem(i).T @ q @ elem(j)
            off.append(z - z.T)
            if q is e:
                skew.append(z - z.T)
            p = elem(i).T + elem(j).T @ q
            assert np.array_equal(p.T @ p, 2 * e)
            arrows.extend(p @ r @ p.T for r in right)
    for x in arrows + M + off:
        assert (x.T == -x).all() and all(
            (a @ x == x @ a).all() for a in (omega_i, J, K)
        )
    assert len(arrows) == 360 and rank(map(form, arrows)) == 136
    assert not add(
        (1, omega),
        (2, squares(skew)),
        (1, squares([np.kron(units(8), r) for r in right])),
    )
    assert not add((2, omega), (1, squares(off)), (2, squares(diag)))
    print("two square decompositions, arrow span 136")
    cycles(f)
    tangent = []
    for w in (J, K):
        for a in M:
            b = a @ w
            assert (
                (b.T == b).all()
                and (b @ w == w @ b).all()
                and not (b.T @ omega_i + omega_i @ b).any()
            )
            # Infinitesimal boost interchanges just two entries of the signed sum.
            for x in [omega_i, J, K] + M:
                expected = (
                    -2 * (a if x is w else w) if x is w or x is a else 0 * omega_i
                )
                assert np.array_equal(b.T @ x + x @ b, expected)
            tangent.append((b @ omega_i - omega_i @ b).ravel())
    t = np.array(tangent)
    assert np.array_equal(t @ t.T, 128 * units(14))
    print("boost tangent Gram 128 I_14")


if __name__ == "__main__":
    run()
