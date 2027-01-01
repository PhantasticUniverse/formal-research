"""Direct finite-parameter theta evaluations of the joint quadratic section jets."""

from itertools import combinations_with_replacement, product

import numpy as np

import verify_blocks as A
import verify_crossing as C
import verify_escape as E
from verify_theta import algebraic, basis, block, kap, lattice, pi, pval


def data(n):
    if n == 2:
        return C.system(
            3, 2, list(combinations_with_replacement(product(range(2), repeat=2), 2))
        )
    b1, b2 = E.test()
    return E.S, b1, b2


def sums(B, sol, d):
    s, f1, f2 = sol
    lam = kap**2 / (4 * pi * d)
    rows = [dict(v) for v in s]
    w1 = [{} for f in s]
    w2 = [{} for f in s]
    for (k, e), u in f1.items():
        A.add(w1[k], u, lam * B[e])
    for (k, (e, h)), u in f2.items():
        A.add(w2[k], u, lam**2 * B[e] * B[h] / (1 + (e == h)))
    names = sorted(set().union(*rows, *w1, *w2))
    index = {j: k for k, j in enumerate(A.basis(d))}
    v = np.array([[index[a] for a, b in c] + [index[b] for a, b in c] for c in names])
    mats = [
        np.array([[complex(row.get(c, 0)) for c in names] for row in rs])
        for rs in [rows, w1, w2]
    ]
    return v, mats


def rank_one(z, d, t, U, V, idx, r):
    # The exponent beyond the diagonal splits through the two integer frequencies.
    M = basis(d)
    n = len(U)
    S = block(np.outer(U, V))
    H = np.zeros((2 * n, 2), dtype=complex)
    H[:n, 0] = U
    H[n:, 1] = V
    G = np.linalg.inv(np.eye(2 * n) + t * S)
    T = np.linalg.inv(np.eye(2) + t * np.array([[0, V @ V], [U @ U, 0]])) @ np.array(
        [[0, 1], [1, 0]]
    )
    assert np.allclose(H @ T @ H.T, S @ G, atol=1e-12)
    k = np.arange(-r, r + 1)

    def side(start, u):
        fs = []
        for j in range(n):
            raw = (
                M[k % d, :]
                * np.exp(-pi / d * k * k + 2j * pi * k * z[start + j])[:, None]
            )
            if u[j] < 0:
                raw = raw[::-1]
            assert abs(u[j]) == 1
            fs.append(raw)
        names, g = np.unique(idx[:, start : start + n], axis=0, return_inverse=True)
        res = []
        for a in names:
            v = np.array([1 + 0j])
            for j, b in enumerate(a):
                v = np.convolve(v, fs[j][:, b])
            res.append(v)
        return np.array(res), g.reshape(-1)

    L, i = side(0, U)
    R, j = side(n, V)
    w = np.arange(-n * r, n * r + 1)
    a = np.stack(np.meshgrid(w, w, indexing="ij"), axis=-1)
    K = np.exp(
        2 * pi * t / d * np.sum((a @ T) * a, axis=-1)
        - 2j * pi * t * (a @ (T @ (H.T @ z)))
    )
    ans = (L @ K @ R.T)[i, j]
    return ans


def four(z, d, t, S, idx, r):
    k = np.indices((2 * r + 1,) * 4).reshape(4, -1).T - r
    phase = lattice(k, z, S, t, d, 0)
    b = np.ravel_multi_index((k % d).T, (d,) * 4)
    V = (
        np.bincount(b, phase.real, minlength=d**4)
        + 1j * np.bincount(b, phase.imag, minlength=d**4)
    ).reshape((d,) * 4)
    M = basis(d)
    grid = np.einsum("abcd,ai,bj,ck,dl->ijkl", V, M, M, M, M, optimize=True)
    return grid[tuple(idx.T)]


def test(n):
    sol = data(n)
    dense(sol, 3 if n == 2 else 5)
    d = 3 if n == 2 else 5
    U = np.array([1, -1, 1, 1])
    V = np.array([-1, -1, 1, -1])
    B = (
        np.array([[0.15 + 0.07j, 0.58 - 0.12j], [-0.23 + 0.09j, 0.4 + 0.21j]])
        if n == 2
        else np.outer(U, V)
    )
    S = block(B)
    zz = np.array([0.23 + 0.17j, -0.25 + 0.22j, 0.26 - 0.14j, 0.18 - 0.28j])[:n]
    z = np.tile(zz, 2)
    idx, (a, b, c) = sums(B, sol, d)

    def vals(point):
        return np.prod(algebraic(point, d)[np.arange(2 * n)[None, :], idx], axis=1)

    ref = vals(z)
    scale = np.abs(a) @ np.abs(ref)
    assert np.min(scale) > 1e-7 and np.max(abs(a @ ref) / scale) < 1e-11
    dz = S @ pval(z) / pi

    def sections(t, w, depth=13):
        x = z + t * dz + np.r_[np.zeros(n), w]
        v = (
            four(x, d, t, S, idx, depth)
            if n == 2
            else rank_one(x, d, t, U, V, idx, depth)
        )
        return (a + t * b + t * t * c) @ v / scale

    def center():
        # Determine the free second normal term using only the even gradients
        unit = np.eye(n)
        h = 1e-5
        J = np.array(
            [(sections(0, h * e, 9) - sections(0, -h * e, 9)) / (2 * h) for e in unit]
        ).T
        assert np.linalg.matrix_rank(J[:-1]) == n
        h = 0.002
        zero = sections(0, np.zeros(n))

        def even(h):
            return (sections(h, np.zeros(n)) + sections(-h, np.zeros(n)) - 2 * zero) / (
                2 * h * h
            )

        g = (4 * even(h / 2) - even(h)) / 3
        w = np.linalg.lstsq(J[:-1], -g[:-1], rcond=None)[0]
        print("second relative mismatch", np.max(abs(g + J @ w)) / (1 + np.max(abs(g))))
        assert np.max(abs(g + J @ w)) / (1 + np.max(abs(g))) < 2e-6
        return w

    w = center()
    h = 0.05
    emax = 0
    for t in (h, h / 2, h / 4, h / 8):
        v = sections(t, w * t * t)
        err = np.max(abs(v))
        diff = np.max(abs(v - sections(t, w * t * t, 16)))
        assert diff < 1e-9 and np.isfinite(err)
        print(
            "dim",
            2 * n,
            "t",
            t,
            "max residual",
            format(err, ".6g"),
            "depth difference",
            format(diff, ".3g"),
        )
        if emax:
            assert err < emax * 0.21
        emax = err
    assert emax < 0.001


def dense(sol, d):
    # Differentiate a normalized Riemann sum via moments of the independent
    # one-dimensional frequencies. This uses no Weierstrass jet formula.
    rng = np.random.default_rng(403)
    n = 2 if d == 3 else 4
    B = (rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))) / 3
    assert np.linalg.matrix_rank(B) == n
    S = block(B)
    idx, (a, b, c) = sums(B, sol, d)
    k = np.arange(-16, 17)
    M = basis(d)[k % d, :]
    err1 = err2 = 0
    for m0 in product([1, -1, 1j, -1j], repeat=n - 1):
        m = np.array(m0 + (1 / np.prod(m0),))
        zz = rng.uniform(0.12, 0.28, n) + 1j * rng.uniform(0.12, 0.28, n)
        z = np.r_[zz, zz * m]
        dz = S @ (pval(z) / pi - z)
        ddz = -S @ dz
        L = np.exp(2j * pi * z[:, None] * k[None, :] - pi * k[None, :] ** 2 / d)
        val, mean, var = [
            ((L * k**j) @ M)[np.arange(2 * n)[None, :], idx] for j in range(3)
        ]
        mean /= val
        var = var / val - mean * mean
        w = val.prod(axis=1)
        sm = mean @ S
        u = 2 * pi / d * (sm * mean).sum(1) + 2j * pi * (mean @ dz)
        cov = ((4 * pi / d * sm + 2j * pi * dz) ** 2 * var).sum(1)
        cov += 2 * (2 * pi / d) ** 2 * ((var @ (S * S)) * var).sum(1)
        v = (u * u + cov) / 2 + 2j * pi * (mean @ ddz)
        v -= 2 * pi / d * ((sm * sm).sum(1) + var @ np.diag(S @ S))
        scale = abs(a) @ abs(w)
        assert np.max(abs(a @ w) / scale) < 1e-9
        r1 = (a @ (u * w) + b @ w) / scale
        r2 = (a @ (v * w) + b @ (u * w) + c @ w) / scale
        J = 2j * pi * (a @ (w[:, None] * mean[:, n:])) / scale[:, None]
        corr = np.linalg.lstsq(J[:-1], -r2[:-1], rcond=None)[0]
        assert np.linalg.matrix_rank(J[:-1]) == n
        err1 = max(err1, np.max(abs(r1)))
        err2 = max(err2, np.max(abs(J @ corr + r2)))
    print(
        "dense full-rank B, graphs",
        4 ** (n - 1),
        "first and second errors",
        f"{err1:.3g}",
        f"{err2:.3g}",
    )
    assert err1 < 1e-9 and err2 < 1e-8


if __name__ == "__main__":
    for n in [2, 4]:
        test(n)
