"""Exact denominator of the marked class in integral Betti homology."""
from itertools import product
from math import gcd, prod

d = 114
N = d**5
reps = [(1, 7, 78, 79, 86, 91), (1, 13, 43, 72, 103, 110), (1, 13, 43, 80, 102, 103)]
if not __debug__:
    raise RuntimeError("Keep assertions enabled")


def ram(j):
    return prod(p-1 if j % p == 0 else -1 for p in (2, 3, 19))


for i, a in enumerate(reps):
    assert a[0] == 1 and all((x+y) % d for x in a for y in a)
    # Coefficients of w_a in the cyclic group ring before evaluation.
    w = [0] * d
    w[0] = 1
    for j in a:
        w = [x - w[(k-j) % d] for k, x in enumerate(w)]
    tr = [sum(c*ram(j+k) for k, c in enumerate(w)) for j in range(d)]
    values = [tr[(76-k) % d] - tr[(38-k) % d] for k in range(d)]
    # Independent signed subset expansion.
    assert values == [sum((-1)**sum(mask) * (ram(76-k+x) - ram(38-k+x))
                          for mask in product((0, 1), repeat=6)
                          for x in [sum(j*v for j, v in zip(a, mask))])
                      for k in range(d)]
    assert gcd(N, *values) == 57
    D = N//57
    assert D == 337792032
    assert (values[76] - values[38]) == 456
    assert D**2 * 456 // N == 2702336256
    print("packet", i, "denominator", D, "primitive square", D**2 * 456 // N)
    print("pairings of D*c against rotated Pham cycles", [v//57 for v in values])
