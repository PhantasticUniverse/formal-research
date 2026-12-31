"""Check the TBI ten-entry input and all auxiliary coefficient formulas.

The transfer identities are from the 2026-12-31 short-transfer note linked
in TRANSFER.md. The curve equations and Jacobian expansion are local.
"""

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")

spec = spec_from_file_location(
    "aux", Path(__file__).resolve().parents[2] / "explicit_aux.py"
)
aux = module_from_spec(spec)
spec.loader.exec_module(aux)
d = 114
beta = (1, 25, 39, 43, 57, 63, 68, 80, 92, 102)


def coefficient(jac, b):
    [term] = [
        (m[4], m[5], c) for m, c in jac.items() if m[:4] == tuple(d - j for j in b)
    ]
    return term


def verify_curves(p):
    n = d // p
    jac = aux.factorization(p)
    count = 0
    for a in range(1, d):
        b = aux.block(p, a)
        if a % n == 0:
            assert 0 in b
            continue
        assert min(b) and sum(b) == 2 * d
        e, j, c = coefficient(jac, b)
        assert e == n - a % n
        assert (j, c) == ((1, (-1) ** (1 + a // n) * 740772) if p == 2 else (0, 493848))
        E, J, C = coefficient(jac, tuple(d - x for x in b))
        assert E + e == n and (j + J) % 2 == 0
        assert c * C * (2 if p == 2 else -3) * (-1) ** ((j + J) // 2) == n * d**5
        count += 1
    assert count == d - p
    print("family", p, "coefficients", count, "opposite pairing", -n)


def pair(a):
    return (a, d - a)


def s2(a):
    return aux.block(2, a)


def s3(a):
    return aux.block(3, a)


def sigma(word, u):
    return tuple(u * x % d for x in word)


def verify_transfers():
    left = [
        (s3(25), s3(26), s2(23), s2(35), s2(43)),
        (pair(12), pair(34), s3(25), s2(11)),
        (s3(25), s2(11)),
    ]
    right = [
        (pair(23), pair(28), pair(35), pair(36), s2(7), s2(44)),
        (pair(11), pair(13), s3(34)),
        (pair(11), pair(13)),
    ]
    for i, a in enumerate(aux.reps):
        x = a + sum(left[i], ())
        y = beta + sum(right[i], ())
        # For each target slot in x choose the first unused matching slot in y.
        unused = list(range(len(y)))
        perm = []
        for value in x:
            k = next(j for j in unused if y[j] == value)
            unused.remove(k)
            perm.append(k)
        assert not unused and len(perm) == (26, 18, 14)[i]
        for u in aux.U:
            for b in (a, beta) + left[i] + right[i]:
                w = sigma(b, u)
                assert min(w) > 0 and sum(w) * 2 == len(w) * d
            assert sigma(x, u) == tuple(sigma(y, u)[j] for j in perm)
        print("packet", i, "length", len(x), "right slots for left, zero based", perm)
    print("Three identities checked at all 36 units.")


if __name__ == "__main__":
    verify_curves(2)
    verify_curves(3)
    verify_transfers()
