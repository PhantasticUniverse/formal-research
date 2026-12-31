"""Compare the actual real two-forms with the complex pair matrix by integer arithmetic."""

from exterior import add, form, wedge, units
from torus import omega_i, J, K, M
from response import spectra, quartic, t2
import numpy as np


def real_part_square(a):
    # Take holomorphic columns (e0+i e1, e2+i e3) and conjugates scaled by -i.
    # Omitting 1/sqrt(2) multiplies a quartic coefficient by four.
    u = units(32)[:, ::2]
    v = units(32)[:, 1::2]
    x = np.column_stack([u, -v])
    y = np.column_stack([v, -u])
    r = form(x.T @ a @ x - y.T @ a @ y)
    s = form(y.T @ a @ x + x.T @ a @ y)
    assert not wedge(r, s)
    return add((1, wedge(r, r)), (-1, wedge(s, s)))


def run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert real_part_square(omega_i) == add((4, t2))
    f = add(
        *[(1, real_part_square(x)) for x in M],
        *[(-1, real_part_square(x)) for x in (omega_i, J, K)],
    )
    assert f == add((4, quartic(spectra())))
    print("real and scaled complex frames agree")


if __name__ == "__main__":
    run()
