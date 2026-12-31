"""Infinitesimal stabilizer test on each Clifford summand."""

import numpy as np
from exterior import add, form, rank, units, wedge
from torus import omega_i, J, K, M, right


def derivative(x, a):
    return wedge(form(x.T @ a + a @ x), form(a))


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    gamma = [-omega_i @ a for a in M + [J, K]]
    for i, g in enumerate(gamma):
        assert np.array_equal(g @ g, (1 if i < 7 else -1) * units(32))
        for u in gamma[:i]:
            assert not (g @ u + u @ g).any()
    u = units(32)
    rows = []
    for k in range(5):
        for mult in [units(32), np.kron(units(8), right[0])]:
            x = u @ mult
            c = add(
                *[(1, derivative(x, a)) for a in M],
                (-1, derivative(x, J)),
                (-1, derivative(x, K)),
            )
            h = derivative(x, omega_i)
            rows.append((rank([c, h]), bool(c), bool(h), c == h))
        u = u @ gamma[k]
    independent = (2, True, True, False)
    fixed = (0, False, False, True)
    only_c = (1, True, False, False)
    jump = (1, True, True, True)
    assert rows == [
        independent,
        fixed,
        jump,
        only_c,
        fixed,
        independent,
        only_c,
        independent,
        independent,
        only_c,
    ]
    print("ten Clifford tests passed")


if __name__ == "__main__":
    run()
