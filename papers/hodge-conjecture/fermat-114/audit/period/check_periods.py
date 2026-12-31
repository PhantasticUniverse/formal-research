"""Independent Fermat-114 marked periods. Python 3.10+, no third-party packages.
Use --csv to emit the positive radical factors for all 108 periods.
"""

import csv
import sys
from fractions import Fraction as Q
from math import gcd, prod

d = 114
N = d**5
units = [j for j in range(d) if gcd(j, d) == 1]
reps = [(1, 7, 78, 79, 86, 91), (1, 13, 43, 72, 103, 110), (1, 13, 43, 80, 102, 103)]
if not __debug__:
    raise RuntimeError("run with assertions enabled")

# Field arithmetic. Construct Phi_114 = (X^38-X^19+1)/(X^2-X+1).
f = [0] * 39
f[0], f[19], f[38] = 1, -1, 1
phi = [0] * 37
for j in reversed(range(37)):
    phi[j] = f[j + 2]
    for k, t in enumerate([1, -1, 1]):
        f[j + k] -= t * phi[j]
assert not any(f) and phi[-1] == 1 and len(units) == 36
power = [(1,) + (0,) * 35]
for j in range(114):
    v = power[-1]
    power.append(tuple(a - v[-1] * b for a, b in zip((0,) + v[:-1], phi)))
assert power[114] == power[0] and len(set(power)) == 114
zero = (0,) * 36


def plus(x, y, k=1):
    return tuple(a + k * b for a, b in zip(x, y))


def mult(x, y):
    r = zero
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                if b:
                    r = plus(r, power[i + j], a * b)
    return r


def sigma(x, u):
    r = zero
    for i, a in enumerate(x):
        if a:
            r = plus(r, power[u * i % d], a)
    return r


def weight(b):
    v = power[0]
    for x in b:
        v = mult(v, plus(power[0], power[x], -1))
    return v


gamma = plus(power[38], power[76], -1)
assert mult(gamma, gamma) == plus(zero, power[0], -3)

# Formal additive vectors of log Gamma(j/d)/sqrt(2*pi) (log of whole
# quotient). Coordinates 1..113 are formal Gamma symbols. The last 59
# coordinates are log primes and log positive 2*sin(pi*j/d).
labels = ["2", "3", "19"] + ["s" + str(i) for i in range(1, 57)]
pivots = {}


def adjust(row, k, c):
    row[k] = row.get(k, Q(0)) + c
    if not row[k]:
        del row[k]


def reduce_row(row):
    for k, relation in pivots.items():
        if k in row:
            coeff = row[k]
            for key, t in relation.items():
                adjust(row, key, -coeff * t)
    return row


def insert(row):
    reduce_row(row)
    k = next((j for j in range(113, 0, -1) if j in row), None)
    if k:
        pivots[k] = {key: v / Q(row[k]) for key, v in row.items()}


for j in range(1, 57):
    insert({j: 1, d - j: 1, "s" + str(j): 1})
insert({57: 2, "2": 1})
for p in (2, 3, 19):
    for j in range(1, d // p):
        row = {j + k * (d // p): 1 for k in range(p)}
        adjust(row, p * j, -1)
        adjust(row, str(p), Q(j * p, d) - Q(1, 2))
        insert(row)
assert len(pivots) == 95


def radical(b):
    row = {}
    for x in b:
        adjust(row, x, 1)
    reduce_row(row)
    assert row.keys() <= set(labels)
    return row


def obstruction(x):
    if gcd(x, d) == 1:
        return Q(4 if x % 3 == 1 else -4, 9)
    if gcd(x, d) == 2:
        return Q(2 if (x // 2) % 3 == 1 else -2, 9)
    return Q(0)


# Verify the separator independently. Lower bounds on ranks modulo 101
# suffice since the mutually orthogonal spaces exhaust dimension 56.
def rank_bound(rows, prime=101):
    basis = {}
    for row in rows:
        v = list(row)
        for j, c in basis.items():
            if v[j]:
                v = [(x - v[j] * y) % prime for x, y in zip(v, c)]
        k = next((j for j, t in enumerate(v) if t % prime), None)
        if k is not None:
            m = pow(v[k], -1, prime)
            basis[k] = [t * m % prime for t in v]
    return len(basis)


sep = [obstruction(j) for j in range(1, 57)]
assert sum(z * z for z in sep) == Q(40, 9)
stick = [[2 * (u * j % d) - d for j in range(1, 57)] for u in units]
assert all(sum(x * z for x, z in zip(row, sep)) == 0 for row in stick)
assert rank_bound(stick) == 18
groups = {}
diffs = set()
for i in range(1, d):
    for j in range(i, d):
        pair = tuple((u * i % d) + (u * j % d) for u in units)
        x, y = groups.setdefault(pair, (i, j))
        if (x, y) != (i, j):
            w = (i, j, d - x, d - y)
            diffs.add(tuple(w.count(k) - w.count(d - k) for k in range(1, 57)))
assert all(sum(x * z for x, z in zip(row, sep)) == 0 for row in diffs)
assert rank_bound(diffs) == 37
assert all(obstruction(d - j) == -obstruction(j) for j in range(1, d))
out = csv.writer(sys.stdout, lineterminator="\n") if "--csv" in sys.argv else None
if out:
    out.writerow(["orbit", "unit", "word"] + labels)
seen = set()
for orbit, a in enumerate(reps):
    w = weight(a)
    assert w != zero and sigma(w, -1) == w
    tr = signed = ell = zval = zero
    for u in units:
        b = tuple(u * x % d for x in a)
        assert min(b) > 0 and sum(b) == 3 * d and tuple(sorted(b)) not in seen
        seen.add(tuple(sorted(b)))
        r = radical(b)
        if out:
            out.writerow(
                [orbit, u, " ".join(map(str, b))] + [r.get(k, 0) for k in labels]
            )
        chi = 1 if u % 3 == 1 else -1
        lam = sum(map(obstruction, b))
        assert lam == 2 * chi
        zval = plus(zval, power[0], int(lam))
        h = plus(power[76 * u % d], power[38 * u % d], -1)
        assert h == plus(zero, gamma, -chi) and h != zero
        assert sigma(h, -1) == sigma(gamma, u)
        # Check equality of the de Rham evaluation with the pairing
        # against the opposite component of c after cancelling N.
        assert mult(h, sigma(h, -1)) == plus(zero, power[0], 3)
        wb = weight(b)
        assert wb == sigma(w, u) and wb != zero
        tr = plus(tr, wb)
        signed = plus(signed, h, int(lam))
        ell = plus(ell, mult(h, sigma(gamma, u)), 2)
    assert tr == plus(zero, power[0], 152)
    assert zval == zero and signed == plus(zero, gamma, -72)
    assert ell == mult(signed, gamma) == plus(zero, power[0], 216)
    ram = lambda t: prod(p - 1 if t % p == 0 else -1 for p in (2, 3, 19))
    assert (
        sum(
            (-1) ** m.bit_count() * ram(sum(x for i, x in enumerate(a) if m >> i & 1))
            for m in range(64)
        )
        == tr[0]
    )
    if not out:
        print(
            f"a{orbit}: Tr(w)={tr[0]}  z^2={Q(152, N)}  c^2={Q(456, N)}  signed=-72*gamma  ell={ell[0]}"
        )
assert len(seen) == 108
if not out:
    print(
        "108 nonzero marked coefficients. Gamma reduction rank 95, all 108 products reduced."
    )
