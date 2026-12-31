"""Finite character tests used by both binomial notes. No geometry is automated."""
from itertools import combinations, permutations
from math import gcd

D = 114
P = 19
WORDS = ((1, 7, 78, 79, 86, 91),
         (1, 13, 43, 72, 103, 110),
         (1, 13, 43, 80, 102, 103))


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert D % P == 0 and all(P % i for i in range(2, P))
    units = [u for u in range(1, D) if gcd(u, D) == 1]
    assert len(units) == 36
    for word, expected in zip(WORDS, (6, 5, 6), strict=True):
        count = 0
        for u in units:
            a = tuple(u * x % D for x in word)
            assert sum(a) == 3 * D
            assert all(x % P for x in a)
            assert all((x+y) % P for x, y in combinations(a, 2))
            assert all((x-y) % 57 for x, y in combinations(a, 2))
            assert all(sum(t) % D for t in combinations(a, 3))
            assert len({x % P for x in a}) == expected
            for w in permutations(a):
                # Progression endpoints in slots 0,2 and 3,5.
                assert (w[0]-w[2]) % P or (w[3]-w[5]) % P
                count += 1
        assert count == 36 * 720
        print(word, "distinct mod 19:", expected, "ordered checks:", count)


if __name__ == "__main__":
    check()
