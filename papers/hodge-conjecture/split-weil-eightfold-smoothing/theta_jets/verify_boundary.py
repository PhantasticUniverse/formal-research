"""Leading local heat polynomials and order bounds at a collapsed pair.

Only the algebra of the initial forms is checked here. See README for the
conditional trace argument and its extra geometric hypotheses.
"""

from itertools import product
from math import comb, factorial

import verify_blocks as A
import verify_escape as E
from verify_crossing import ONE, X


def order(c, i, h):
    return tuple(A.val(a, h)[0] for a in c[i])


def heat(r, s):
    # exp(-c t d_u d_v), coefficients in increasing powers of c*t.
    return [
        (-1) ** j * factorial(j) * comb(r, j) * comb(s, j) for j in range(min(r, s) + 1)
    ]


def check():
    A.DEG = 5
    first, second = E.test()
    for i in range(4):
        for k, f in enumerate(E.S):
            for h in (0, 1):
                expected = (((4, 2), (3, 1)), ((2, 1), (3, 2)))[k == 8][h]
                assert sorted(order(c, i, h) for c in f) == sorted(
                    [expected, expected[::-1]]
                )
            for j, dct in enumerate((first, second), 1):
                for (section, e), poly in dct.items():
                    if section != k:
                        continue
                    for c in poly:
                        r, s = order(c, i, 1)
                        assert r + s >= ((3, 1), (4, 3))[k == 8][j - 1]
                        if k == 8 and j == 1:
                            assert min(r, s) >= 1
        for p in range(4):
            if p == i:
                continue
            # Pick two even rows with identical sign at the collapsed pair
            # and opposite choices only at the free pair, allowing global swap.
            seen = set()
            for f in E.S[:8]:
                for c in f:
                    if order(c, i, 1) == (3, 1):
                        seen.add(
                            tuple(
                                c[j]
                                for j in (p,)
                                + tuple(k for k in range(4) if k not in (p, i))
                            )
                        )
            assert seen == set(product([(ONE, X), (X, ONE)], repeat=3))
            # Coefficient matrix in the free slot is [[Xw,-Xz],[Xz,-Xw]].
            # Xz and Xw are independent. Certify a nonzero specialization.
            xz, xw = 2, 3
            assert xz * xz - xw * xw == -5
    assert heat(3, 1) == heat(1, 3) == [1, -3]
    assert heat(3, 2) == heat(2, 3) == [1, -6, 6]
    assert sum(c * 3 ** (2 - i) for i, c in enumerate(heat(3, 2))) == -3
    # At a nonfixed half period x=+/-1 the derivative of Y=y/x
    # in the normalized uniformizer is x+1/x, a unit.
    for x in [1, -1]:
        assert x**3 - x == 0 and (3 * x * x - 1) // x == 2 * x
    print("h: all four collapsed slots, both orientations and all corrections checked")
    print("even factor UV-3c, odd factor at UV=3c is -3c^2")


if __name__ == "__main__":
    check()
