"""Independent integer certificate for the alpha1 surface parameter source.

Use P_i(T) of degree at most (7,2,3,12), T=t^19, g=t^5. The output in
the affine alpha1 model has coordinates P_i(t^19)/t^(5*weight_i).
Impose a(1)=-1, c(1)=-1, y(1)=3 on the 25 coefficient equations. These
lifts of the mod-3 evaluations put the characteristic-zero point in the
torus. The slice family itself fixes only c(1)=-1.

All matrix entries are ordinary integers. Polynomial derivatives below are
computed by evaluating each perturbed product over dual numbers, without
an explicit gradient formula. The determinant uses fraction-free elimination.
Run with python3 -IB check_alpha.py. No third-party modules are required.
"""

if not __debug__:
    raise RuntimeError("Enable assertions")

WEIGHTS = (7, 2, 3, 12)
SEED = tuple([int(x) for x in s] for s in ("21220100", "212", "1211", "1101100200120"))
# Repeated indices separately encode powers in each term.
TERMS = ((0, 0, 0, 2), (0, 1, 2, 2, 2, 2, 2), (0, 0, 1, 1, 1, 1, 1), (3, 3), (1, 2, 4))
ZERO = ([0], [0], [0], [0])


def add(f, g):
    out = [0] * max(len(f), len(g))
    for a in (f, g):
        for k, x in enumerate(a):
            out[k] += x
    return out


def mul(f, g):
    out = [0] * (len(f) + len(g) - 1)
    for j, a in enumerate(f):
        for k, b in enumerate(g):
            out[j + k] += a * b
    return out


def dual(forms, perturb=ZERO):
    values = (*forms, [0] * 5 + [1])  # last variable represents g^19 = T^5
    tangents = (*perturb, [0])
    result = [0] * 25
    derivative = [0] * 25
    for term in TERMS:
        a, b = [1], [0]
        for i in term:
            a, b = mul(a, values[i]), add(mul(a, tangents[i]), mul(b, values[i]))
        result, derivative = add(result, a), add(derivative, b)
    assert len(result) == len(derivative) == 25
    return result, derivative


def det(matrix):
    m = [list(row) for row in matrix]
    size = len(m)
    assert all(len(row) == size for row in m)
    d = sign = 1
    for i in range(size - 1):
        j = next((j for j in range(i, size) if m[j][i]), None)
        if j is None:
            return 0
        if i != j:
            m[i], m[j] = m[j], m[i]
            sign = -sign
        for r in range(i + 1, size):
            for c in range(i + 1, size):
                x = m[r][c] * m[i][i] - m[r][i] * m[i][c]
                m[r][c], rem = divmod(x, d)
                assert rem == 0
        d = m[i][i]
    return sign * m[-1][-1]


def main():
    assert tuple(len(f) - 1 for f in SEED) == WEIGHTS
    assert [sum((*WEIGHTS, 19)[j] for j in t) for t in TERMS] == [24] * 5
    assert all(x % 3 == 0 for x in dual(SEED)[0])
    evals = tuple(sum(f) % 3 for f in SEED)
    assert evals == (2, 2, 2, 0)
    speed = tuple(
        sum((19 * j - 5 * w) * x for j, x in enumerate(f)) % 3
        for f, w in zip(SEED, WEIGHTS)
    )
    assert speed == (0, 0, 1, 0)
    # In the kernel of the three evaluation constraints a,c,y, use the
    # basis (T-1)T^j for their variations. For b retain all monomials.
    matrix = []
    for i, w in enumerate(WEIGHTS):
        for j in range(w + (i == 1)):
            direction = list(ZERO)
            direction[i] = [0] * j + ([1] if i == 1 else [-1, 1])
            matrix.append(dual(SEED, direction)[1])
    assert len(matrix) == 25
    value = det(matrix)
    assert value % 3 != 0
    # In the affine target, b can be solved for at the reduced point.
    local = tuple([v] for v in evals)
    assert sum(dual(local, ([0], [1], [0], [0]))[1]) % 3 != 0
    # Exact exponent arithmetic for the model-to-quotient isomorphism.
    forward = ((3, -1, 0, 0), (1, 0, 4, 0), (2, 4, -1, 0), (0, -1, -1, 2), (1, 1, 0, 1))
    inverse = (
        (0, -7, -12, -16, 32),
        (-1, -21, -36, -48, 96),
        (-1, -23, -40, -53, 106),
        (-1, -22, -38, -50, 101),
    )
    for j, col in enumerate(zip(*forward)):
        assert sum(x * y for x, y in zip(col, (1, 25, 43, 57, -114))) == 0
        for i, row in enumerate(inverse):
            assert sum(x * y for x, y in zip(col, row)) == int(i == j)
    assert abs(det(forward[:4])) == 114
    print("F mod 3: all 25 coefficients vanish")
    print("evaluation and normalized speed mod 3:", evals, speed)
    print("restricted determinant mod 3:", value % 3)
    print("alpha1 affine torus inverse and Kummer relation verified")


if __name__ == "__main__":
    main()
