"""Exact polar ranks and decomposable generators for both split boundary rays."""

from itertools import combinations
import numpy as np
from exterior import units, rank
from response import ia, ib, j, m, spectra


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    h = spectra()
    e, i2 = units(8), units(2)
    sym = (i2, np.diag([1, -1]), i2[::-1])
    groups = [
        [np.kron(a, t) for a in m for t in sym],
        [np.kron(a @ b, t) for a, b in combinations(m, 2) for t in sym],
        [np.kron(a @ b @ c, j) for a, b, c in combinations(m, 3)],
        [np.kron(e, j)],
    ]
    u = units(16)[0] + units(16)[3]
    assert all(
        rank(dict(enumerate(u @ p)) for p in group) == k
        for group, k in zip([groups[i] for i in (0, 1, 3)], (15, 15, 1))
    )
    # Rows of this pair basis have squared length eight.
    basis = np.stack([p for group in groups for p in group])
    assert np.array_equal(basis, -basis.transpose(0, 2, 1))
    rows = basis[:, ia, ib]
    assert np.array_equal(rows @ rows.T, 8 * units(120))
    parts = np.split(rows, [21, 84, 119])
    for part, scalar in zip(parts, (-4, 4, 0, 24)):
        assert np.array_equal(part @ h, scalar * part)

    # Encode a Gaussian vector by its two real integer columns.
    zero = 0 * e[0]

    def vector(x, y, x1=zero, y1=zero):
        return np.stack(
            [np.stack([x, y], axis=1).ravel(), np.stack([x1, y1], axis=1).ravel()],
            axis=1,
        )

    def masses(u, v):
        a, b = u.T
        c, d = v.T
        t = np.outer(a, c) - np.outer(b, d)
        s = np.outer(a, d) + np.outer(b, c)
        w = np.stack([(x - x.T)[ia, ib] for x in [t, s]], axis=1)
        size = (w * w).sum()
        assert size > 0
        dots = [((p @ w) ** 2).sum() for p in parts]
        assert all(x % size == 0 for x in dots)
        return np.array(dots) // size

    table = np.stack(
        [
            masses(vector(e[0], zero), vector(zero, e[0])),
            masses(vector(e[0], e[2], e[1], e[3]), vector(e[2], -e[0], -e[3], e[1])),
            masses(vector(e[0], zero, e[1]), vector(e[2], zero, -e[3])),
            masses(vector(e[0], zero, e[1]), vector(e[2], zero, e[3])),
            masses(vector(e[0], zero, e[1]), vector(zero, e[0], zero, e[1])),
        ]
    )
    assert np.array_equal(
        table, [[0, 0, 7, 1], [0, 6, 1, 1], [0, 8, 0, 0], [4, 4, 0, 0], [0, 0, 8, 0]]
    )
    print("polar ranks 15,15,1; eighths", table.tolist())
    # The weighted average is sum_j weight_j * projector_j / dim_j.
    for weights, target in [
        ([2, 1, 6, 0, 0], 4 * units(120) + h),
        ([0, 0, 4, 7, 5], 24 * units(120) - h),
    ]:
        totals = np.array(weights) @ table
        # Clear denominators with integer arithmetic.
        factor = 8 * sum(weights) * 8 * 63 * 35 * 21
        average = sum(
            (factor // (8 * sum(weights) * 8 * len(p))) * n * (p.T @ p)
            for p, n in zip(parts, totals)
        )
        assert np.array_equal(np.trace(target) * average, factor * target)
        print("trace-normalized identity OK", weights, "trace", np.trace(target))


if __name__ == "__main__":
    run()
