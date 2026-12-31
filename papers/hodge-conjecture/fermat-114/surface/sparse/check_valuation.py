"""Formal reflection and multiplication relations, with only the v_3 column.
No valuation is assigned to any individual Gamma value.  Elimination only
uses a row if the Gamma symbols cancel in the final combination.
"""
from fractions import Fraction as Q
from math import gcd

D = 114
WORDS = ((1, 7, 78, 79, 86, 91),
         (1, 13, 43, 72, 103, 110),
         (1, 13, 43, 80, 102, 103))


def row(positive, negative, valuation):
    # Column j-1 encodes log(Gamma(j/D)/sqrt(2*pi)).
    r = [Q(0)] * (D - 1) + [Q(valuation)]
    for j in positive:
        r[j-1] += 1
    for j in negative:
        r[j-1] -= 1
    return r


def equations():
    for j in range(1, D//2 + 1):
        yield row((j, D-j), (), -Q(1, 2) if D//gcd(j, D) == 3 else 0)
    for p in (2, 3, 19):
        for j in range(1, D//p):
            v = Q(1, 2) - Q(j*p, D) if p == 3 else Q(0)
            yield row(range(j, D, D//p), (p*j,), v)


def reduce_using(r, basis):
    for j, b in basis:
        if r[j]:
            r = [x-r[j]*y for x, y in zip(r, b)]
    return r


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    basis = []
    for r in equations():
        r = reduce_using(r, basis)
        j = next((i for i, x in enumerate(r) if x), None)
        if j is not None:
            assert j < D - 1, "Inconsistent valuation on algebraic factors"
            basis.append((j, [x/r[j] for x in r]))
    assert len(basis) == 95
    for a, expected in zip(WORDS, (59, 15, 45), strict=True):
        values = []
        for u in range(1, D):
            if gcd(u, D) != 1:
                continue
            r = reduce_using(row((x*u % D for x in a), (), 0), basis)
            assert not any(r[:-1])
            v = -r[-1]
            assert v.denominator == 76
            values.append(v)
        assert len(values) == 36 and values[0] == Q(expected, 76)
        print(a, "representative v3(H):", values[0], "all 36 denominators: 76")


if __name__ == "__main__":
    check()
