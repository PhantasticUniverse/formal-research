"""Independent complex-analytic checks. Floating point diagnostics, not rank proofs."""

from functools import lru_cache
from itertools import product

import numpy as np

import verify_blocks as A

pi = np.pi


def raw(z, d, spin=0, order=2):
    # degree d theta functions, characteristic (spin,spin)
    z = np.asarray(z).reshape(-1)
    k = (np.arange(-6, 7) * d)[:, None] + np.arange(d) + spin
    w = np.exp(-pi / d * k**2 + 2j * pi * k * (z[:, None, None] + spin / d))
    return [np.sum(w * (2j * pi * k) ** j, axis=1) for j in range(order + 1)]


def derivs(z):
    a, ap = [w[:, 0] for w in raw(z, 1, 0, 1)]
    b, bp = [w[:, 0] for w in raw(z, 1, 0.5, 1)]
    return a, b, ap / a, bp / b


kap = raw([0], 1, 0.5, 1)[1][0, 0] / raw([0], 1)[0][0, 0]
assert abs(kap.imag) < 1e-14


def algebraic(z, d):
    a, b, log_a, m = derivs(z)
    x = (a / b) ** 2
    y = x * (log_a - m) / kap
    assert np.max(abs(y * y - x**3 + x) / (1 + abs(x) ** 3)) < 1e-11
    return np.stack([a * b ** (d - 1) * x**i * y**j for i, j in A.basis(d)], axis=1)


@lru_cache(None)
def basis(d):
    rng = np.random.default_rng(371)
    z = rng.uniform(-0.43, 0.43, 40) + 1j * rng.uniform(-0.4, 0.4, 40)
    M = np.linalg.lstsq(
        raw(z[:18], d, 0.5 if d == 4 else 0)[0], algebraic(z[:18], d), rcond=None
    )[0]
    assert np.max(abs(raw(z, d, 0.5 if d == 4 else 0)[0] @ M - algebraic(z, d))) < 1e-10
    v = np.array([1j ** ((d - 1 + A.character(a)) % 4) for a in A.basis(d)])
    assert np.allclose(
        algebraic(1j * z, d),
        np.exp(d * pi * z * z)[:, None] * v * algebraic(z, d),
        rtol=1e-11,
        atol=1e-11,
    )
    tors = np.array([0, 0.5, 0.5j, 0.5 + 0.5j])
    val = raw(tors, d, 0.5 if d == 4 else 0)[0] @ M
    assert np.all(np.linalg.norm(val, axis=1) > 0.01)
    if d == 4:
        assert np.all(np.sum(abs(val) > 1e-8, axis=1) == [1, 2, 2, 1])
        assert np.allclose(raw(z + 1, d, 0.5)[0] @ M, -algebraic(z, d))
        assert np.allclose(
            raw(z + 1j, d, 0.5)[0] @ M,
            -np.exp(d * pi - 2j * pi * d * z)[:, None] * algebraic(z, d),
        )
    return M


def product_rows(M):
    t = M[0]
    for v in M[1:]:
        t = (t[:, :, None] * v[:, None, :]).reshape(len(t), -1)
    return t


def evaluate(pts, d):
    t = [raw(z, d, 0.5 if d == 4 else 0, 1) for z in pts.T]
    a, b = [
        [v[o] * np.exp(-pi * d * z.imag**2)[:, None] for v, z in zip(t, pts.T)]
        for o in (0, 1)
    ]
    return a, b, product_rows(a)


def points(omega):
    rng = np.random.default_rng(5383)
    z = rng.uniform(-0.5, 0.5, (180, 2)) + 1j * rng.uniform(-0.5, 0.5, (180, 2))
    return np.vstack(
        [np.column_stack((z, z * [m, omega / m])) for m in (1, -1, 1j, -1j)]
    )


def pval(z):
    a, b, log_a, m = derivs(z)
    return pi * z + (log_a + m) / 2


def check4(d, om):
    pts = points(om)
    a, b, V = evaluate(pts, d)
    U, s, W = np.linalg.svd(V, full_matrices=False)
    k0 = sum(s > s[0] * 1e-9)
    assert s[k0 - 1] / s[0] > 1e-6 and s[k0] / s[0] < 1e-12
    K = W[k0:].conj().T
    assert np.linalg.norm(V @ K) < 1e-10
    if d == 3 and om == 1j:
        assert np.linalg.norm(V @ K.conj()) > 1
    U = U[:, :k0]
    deriv = [
        product_rows([b[i] if i == j else a[i] for i in range(4)]) @ K for j in range(4)
    ]
    constraints = []
    for p, q in product(range(2), repeat=2):
        # Here the graph is parameterized by its original real coordinates.
        y = pts[:, 2 + p] / pts[:, p]
        v = pts[:, 2 + q] / pts[:, q]
        z = pts[:, p]
        w = pts[:, 2 + q]
        dt = (w.conj() - w)[:, None] * deriv[p] + (z.conj() - z)[:, None] * deriv[2 + q]
        dt -= (
            product_rows([b[i] if i in (p, 2 + q) else a[i] for i in range(4)])
            @ K
            / (d * pi)
        )
        if p != q:

            def Z(x):
                return (pval(x) - pi * x.conj()) / pi

            dt += (
                Z(z)[:, None] * deriv[2 + q]
                - (y / v * Z(pts[:, q]))[:, None] * deriv[2 + p]
            )
        constraints.append(dt - U @ (U.conj().T @ dt))
    _, s1, W1 = np.linalg.svd(np.vstack(constraints), full_matrices=False)
    k1 = sum(s1 > 1e-8)
    assert s1[k1 - 1] > 1e-5 and s1[k1] < 1e-10
    L = K @ W1[k1:].conj().T
    neg = evaluate(points(-om), d)[2]
    dimensions = (
        K.shape[1],
        np.linalg.matrix_rank(neg @ K, tol=1e-8),
        L.shape[1],
        np.linalg.matrix_rank(neg @ L, tol=1e-8),
    )
    assert (
        dimensions == {3: (6, 4, 3, 1), 4: (66, 34, 58, 26), 5: (289, 112, 269, 96)}[d]
    ), dimensions
    print("theta4", d, om, tuple(map(int, dimensions)), flush=True)


def block(B):
    z = np.zeros_like(B)
    return np.block([[z, B], [B.T, z]])


def lattice(k, Z, S, t, d, spin):
    M = np.linalg.inv(np.eye(len(Z)) + t * S)
    Om = 1j * M @ (np.eye(len(Z)) - t * S)
    z = M @ Z
    assert np.min(np.linalg.eigvalsh(Om.imag)) > 0.70
    return np.exp(
        (1j * pi / d) * np.sum((k @ Om) * k, axis=1) + 2j * pi * (k @ (z + spin / d))
    )


def lattice_check(d):
    spin = 0.5 if d == 4 else 0
    z = np.array([0.15 + 0.12j, -0.23 + 0.17j, 0.31 - 0.13j, 0.22 + 0.08j])
    S = block(np.array([[0.2 + 0.11j, 0.35 - 0.1j], [-0.3 - 0.09j, 0.4 + 0.2j]]))
    idx = [0, 1, 2, 1]
    k = np.indices((9,) * 4).reshape(4, -1).T * d - 4 * d + np.array(idx) + spin
    a, b = [[raw([z[i]], d, spin, 1)[j][0, idx[i]] for i in range(4)] for j in range(2)]
    A0 = np.prod(a)
    dZ = S @ (z.conj() - z)
    A1 = A0 * sum(b[i] / a[i] * dZ[i] for i in range(4))
    A1 -= (
        A0
        * sum(
            S[i, j] * (b[i] / a[i]) * (b[j] / a[j])
            for i, j in product(range(2), range(2, 4))
        )
        / (pi * d)
    )

    def f(t):
        return lattice(k, z + t * S @ z.conj(), S, t, d, spin).sum()

    eps = 2e-6
    err = abs((f(eps) - f(-eps)) / (2 * eps) - A1) / (1 + abs(A1))
    assert abs(f(0) - A0) < 1e-11 and err < 1e-8
    print("direct sum", d, "relative derivative error", f"{err:.2e}", flush=True)


def gauge_check():
    """Compare all five exact basis jets with direct Fourier derivatives."""
    from math import comb

    from verify_cubic import jet

    z = np.array([0.15 + 0.1j, -0.28 + 0.21j, 0.29 - 0.13j, 0.2 + 0.32j])
    theta = [a @ basis(5) for a in raw(z, 5, 0, 3)]
    a, b, la, m = derivs(z)
    x = (a / b) ** 2
    y = x * (la - m) / kap
    f = a * b**4
    L = 5 * (pi * z - pval(z))
    w = [np.ones(len(z)), L, L * L + 5 * pi, L**3 + 15 * pi * L]
    for j in range(4):
        t = (
            sum(comb(j, r) * w[j - r][:, None] * theta[r] for r in range(j + 1))
            * (2 / kap) ** j
        )
        pred = f[:, None] * np.stack(
            [
                sum(coef * x**u * y**v for (u, v), coef in jet(c, j).items())
                for c in A.basis(5)
            ],
            axis=1,
        )
        e = np.max(abs(t - pred) / (1 + abs(t)))
        print("frozen gauge", j, e)
        assert e < 1e-10


if __name__ == "__main__":
    for d in (3, 4, 5):
        basis(d)
        lattice_check(d)
        for om in [1, -1, 1j, -1j]:
            check4(d, om)
    gauge_check()
