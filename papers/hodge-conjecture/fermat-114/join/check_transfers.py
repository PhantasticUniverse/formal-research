"""Check marked transfers with exact homology coefficients, including signs."""

from fractions import Fraction
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions")

d = 114
U = tuple(j for j in range(d) if gcd(d, j) == 1)
beta = (1, 25, 39, 43, 57, 63, 68, 80, 92, 102)
words = ((1, 7, 78, 79, 86, 91), (1, 13, 43, 72, 103, 110), (1, 13, 43, 80, 102, 103))


def block(p, j):
    if p == 1:
        return j, d - j
    if p == 2:
        return j, j + 57, -2 * j % d, 57
    assert p == 3
    return j, j + 38, j + 76, -3 * j % d


def twist(w):
    v = [0] * 56
    for u in U:
        for j in w:
            k = u * j % d
            if k != 57:
                v[min(k, d - k) - 1] += (1 if k < 57 else -1) * (
                    1 if u % 3 == 1 else -1
                )
    return tuple(v)


def test(i, right, left):
    # Starting at beta, append right, shuffle, then remove left in reverse.
    R = [block(*v) for v in right]
    L = [block(*v) for v in left]
    src = beta + sum(R, ())
    dest = words[i] + sum(L, ())
    unused = list(range(len(src)))
    perm = []
    for j in dest:
        k = next(k for k in unused if src[k] == j)
        perm.append(k)
        unused.remove(k)
    assert perm[0] == 0 and not unused
    inv = sum(x > y for j, x in enumerate(perm) for y in perm[j + 1 :])
    signed = (-1) ** inv * Fraction(d) ** (len(R) - len(L))
    # Check the inverse normalization character by character.
    for u in U:
        sig = lambda w: tuple(u * j % d for j in w)
        for w in [beta, words[i]] + R + L:
            assert min(sig(w)) > 0 and 2 * sum(sig(w)) == d * len(w)
        c0 = -1 if u % 3 == 1 else 1  # coefficient divided by gamma
        c, w = Fraction(c0), sig(beta)
        for t in R:
            w = w + sig(t)
            c *= d
        w = tuple(w[k] for k in perm)
        c *= (-1) ** inv
        for t in reversed(L):
            assert w[-len(t) :] == sig(t)
            w = w[: -len(t)]
            # Adjoint scalar -1 and inverse factor -1/d.
            c = (-c) * Fraction(-1, d)
        assert c == c0 * signed and w == sig(words[i])
    print(
        "packet",
        i,
        "length",
        len(perm),
        "inversions",
        inv,
        "raw coefficient ratio",
        signed,
        "normalizer",
        1 / signed,
    )
    print("source slots in destination order", *perm)


if __name__ == "__main__":
    V = twist(words[0])
    assert V == twist(words[1]) == twist(words[2])
    B = block(2, 1)
    assert B == (1, 58, 112, 57) and any(twist(B))
    assert V == twist(beta + B) == tuple(x + y for x, y in zip(twist(beta), twist(B)))
    assert all(sum(j * u % d for j in B) == 2 * d for u in U)
    print("One B2(1) correction gives equality on all 56 signed coordinates")
    test(
        0,
        [(1, 23), (1, 28), (1, 35), (1, 36), (2, 7), (2, 44)],
        [(3, 25), (3, 26), (2, 23), (2, 35), (2, 43)],
    )
    test(1, [(1, 11), (1, 13), (3, 34)], [(1, 12), (1, 34), (3, 25), (2, 11)])
    test(2, [(1, 11), (1, 13)], [(3, 25), (2, 11)])
