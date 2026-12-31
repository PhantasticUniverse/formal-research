"""Optional numerical experiment. Finite boxes and rounding, no equality claim."""

from itertools import product
import numpy as np


def samples():
    # Preserve the original Fano ordering and pseudorandom sample points.
    a = np.zeros((7, 8, 8))
    for i in range(7):
        a[i, i + 1, 0] = 1
        for x, y, z in [(0, 1, 3), (1, 3, 0), (3, 0, 1)]:
            a[(i + x) % 7, 1 + (i + z) % 7, 1 + (i + y) % 7] = 1
    a -= a.transpose(0, 2, 1).copy()
    rng = np.random.default_rng(0)
    rng.normal(size=78)
    u = (rng.normal(size=7) + 1j * rng.normal(size=7)) * 0.1
    t = np.sqrt(u @ u - 1)
    if t.imag < 0:
        t = -t
    w = (rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8))) * 0.06
    return t, [np.einsum("i,ijk->jk", u, a), w - w.T]


def half_grid(bits, n):
    x = np.arange(-n, n + 1)
    return (
        np.stack(np.meshgrid(*([x] * 4), indexing="ij"), axis=-1).reshape(-1, 4)
        + bits / 2
    )


def table(t, u):
    # Sum over each X parity separately. The Y parities factor by coordinate.
    parity = list(map(np.array, product([0, 1], repeat=4)))
    grids = [half_grid(b, 2) for b in parity]
    yy = np.arange(-6, 7)[:, None] + np.array([0, 0.5])
    rows = []
    for first, r in product(grids, repeat=2):
        w = np.exp(2j * np.pi * t * ((first * first).sum(1)[:, None] + (r * r).sum(1)))
        i, j = np.where(abs(w) > 1e-18 * abs(w).max())
        z = 2 * np.concatenate([first[i], r[j]], axis=1) @ u.T
        a = np.exp(2j * np.pi * (t * yy**2 + z[:, :, None, None] * yy)).sum(axis=2)

        def factors(v):
            return np.einsum("na,nb,nc,nd->nabcd", *v.transpose(1, 0, 2)).reshape(
                len(v), 16
            )

        rows.append(((w[i, j, None] * factors(a[:, :4])).T @ factors(a[:, 4:])).ravel())
    return np.array(rows)


def run():
    t, us = samples()
    for u in us:
        if t.imag <= np.linalg.norm(u.imag, 2):
            raise ValueError("period outside upper half-space")
        v = table(t, u)
        print("maximum interchange error", abs(v - v.T).max())
        for decimals in (8, 9, 10):
            keys = set()
            for x in v.flat:
                pair = (round(float(x.real), decimals), round(float(x.imag), decimals))
                keys.add(min(pair, tuple(-a for a in pair)))
            print(decimals, "decimal places:", len(keys), "bins up to sign")


if __name__ == "__main__":
    run()
