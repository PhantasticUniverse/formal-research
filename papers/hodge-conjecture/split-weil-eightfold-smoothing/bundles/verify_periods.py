"""Period incidence, normalized slice factors and Fourier duality."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

from verify_presentation import add, expansion, gaussian, target, wedge


def rank(matrix):
    basis = {}
    for v in matrix:
        v = list(map(Q, v))
        for i in range(len(v)):
            x = v[i]
            if not x:
                continue
            if i in basis:
                v = [a - x * b for a, b in zip(v, basis[i])]
            else:
                basis[i] = [a / x for a in v]
                break
    return len(basis)


def period(model):
    alphabet = "xy+" if model == "rotation" else "xy+i"
    matrix = [
        [int(j == c) for j in word for c in alphabet]
        for word, m in expansion(model).items()
        if m > 0
    ]
    assert rank(matrix) == 4 * len(alphabet)

    def shape():
        return [[0] * 8 for _ in range(8)]

    ops = []
    for s in range(4):
        i = 2 * s
        for c in alphabet:
            v = [0] * 8
            v[i], v[i + 1] = {"x": (1, 0), "y": (0, 1), "+": (1, 1), "i": (1, 1j)}[c]
            ops.append([[x * y.conjugate() for y in v] for x in v])
    J = shape()
    for s in range(4):
        i = 2 * s
        if model == "rotation":
            J[i][i + 1] = -1
            J[i + 1][i] = 1
        else:
            J[i][i] = 1j
            J[i + 1][i + 1] = -1j

    def equations(M, all_ops):
        result = []
        for i, j in product(range(8), repeat=2):
            result.append(
                sum(M[i][k] * J[k][j].conjugate() - J[i][k] * M[k][j] for k in range(8))
            )
        if all_ops:
            for H in ops:
                for i, j in combinations(range(8), 2):
                    result.append(
                        sum(M[k][i] * H[k][j] - M[k][j] * H[k][i] for k in range(8))
                    )
        assert all(x == complex(int(x.real), int(x.imag)) for x in result)
        return [int(a) for x in result for a in (x.real, x.imag)]

    dims = []
    for all_ops in (False, True):
        cols = []
        for i in range(8):
            for j in range(i, 8):
                for v in (1, 1j):
                    M = shape()
                    M[i][j] = M[j][i] = v
                    cols.append(equations(M, all_ops))
        d = len(cols) - rank(cols)
        assert d % 2 == 0
        dims.append(d // 2)
    assert dims == [16, 4 if model == "rotation" else 0]
    print(model, "Weil disk and presentation tangent dimensions", *dims)


def fourier(g):
    # Integrate exp(sum x_i ^ xhat_i) on one real four-torus.
    p = {0: 1}
    for i in range(4):
        p = wedge(p, {0: 1, (1 << i) | (1 << (4 + i)): 1})
    d = wedge(g, p)
    out = {}
    for k, x in d.items():
        if k & 15 != 15:
            continue
        term = {0: x}
        for i in range(4):
            if k & (16 << i):
                term = wedge(term, {1 << (i ^ 1): (-1) ** i})
        add(out, term)
    return out


def control():
    assert fourier({0: 1}) == {15: 1} and fourier({15: 1}) == {0: 1}
    for j in (1, 5, 9):
        assert fourier({0: 1, 3: j, 12: j, 15: j * j}) == {
            0: j * j,
            3: -j,
            12: -j,
            15: 1,
        }
    for model in ["rotation", "diagonal"]:
        for d in target(model):
            assert fourier(d) == d
    print("principal Fourier transform fixes primitive slot forms")


def cycle():
    def count(a, b):
        z = complex(a, b)
        w = z.conjugate()

        def norm(x):
            return int(x.real) ** 2 + int(x.imag) ** 2

        slopes = [1, -1, 1j, -1j]
        graph = sum(
            prod(norm(w - m * z) for m in ms)
            for ms in product(slopes, repeat=4)
            if prod(ms) == 1
        )
        diag = 64 * (2 * (a * a + b * b)) ** 4
        eight = gaussian([(a, b)] * 8)[0]
        assert graph == diag + 128 * eight
        return graph

    for a, b in product(range(-3, 4), repeat=2):
        count(a, b)
    assert 625 * count(1, 0) - count(2, 1) == 147456
    print("actual graph cycle slices", count(1, 0), count(2, 1), "Delta 147456")


if __name__ == "__main__":
    for model in ["rotation", "diagonal"]:
        period(model)
    control()
    cycle()
