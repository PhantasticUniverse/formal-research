"""Short secant test. Optional argument: root of the fermat-114 tree."""
import csv
import sys
from pathlib import Path
from itertools import permutations
from math import gcd

if not __debug__:
    raise RuntimeError("assertions required")
root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "centres"))
from curve_jets import labels, solve, moddet

with (root / "pencil" / "forms.csv").open() as fp:
    table = {int(row["j"]): row for row in csv.DictReader(fp)}
starts, offsets = (29, 65, 107), (0, 2, 6)
def k(j):
    return (pow(-17, -1, 114) * j) % 114

for a in starts:
    factors = set()
    for h in offsets:
        j = a + h
        row = table[j]
        assert gcd(j, 114) == 1 and k(j) in labels and row["rank"] == "1"
        factors.add((8*j//114, -9*j//114, row["polynomial_in_ascending_order"]))
    assert len(factors) == 1
    print("start, exponents and common numerator", a, *factors.pop())

n = 6
jets = solve(n)
def mul(s, t):
    return [sum(s[i]*t[r-i] for i in range(r+1)) % 5 for r in range(n)]
mat = []
for perm in permutations(offsets):
    ks = [k(a+h) for a,h in zip(starts, perm)]
    z = [1] + [0]*(n-1)
    for label in ks:
        z = mul(z, [row[labels.index(label)] for row in jets])
    print("labels", ks, "product jet", z)
    mat.append(z)
assert moddet(mat) == 1
print("product jet determinant mod 5", moddet(mat))

from fractions import Fraction as Q
def pmul(f,g):
    z = [0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            z[i+j] += a*b
    return z

def normalized(j,b):
    row = table[j]
    e, f = b-8*j//114, -b-1-(-9*j//114)
    assert min(e,f)>=0
    poly=[1]
    for _ in range(e):
        poly=pmul(poly,[1,4,3,-2])
    for _ in range(f):
        poly=pmul(poly,[1,6,9,1])
    r = int(row["dimension"])
    assert len(poly)<=r
    if gcd(j,114)!=1 or not int(row["rank"]):
        return False
    proj=list(map(Q,row["projector_by_rows"].split()))
    return any(sum(x*y for x,y in zip(proj[i*r:i*r+r],poly)) for i in range(r))

for b,(lo,hi) in enumerate([(26,42),(39,56),(51,71),(64,85),(77,99),(89,113)],2):
    nonzero=[j for j in range(lo,hi+1) if normalized(j,b)]
    print("b", b, "interval", (lo,hi), "active", nonzero)
    assert nonzero==([29,31,35,37,41] if b==2 else [])
pair=[]
for j,l in ((29,37),(31,35)):
    a,b=([row[labels.index(k(i))] for row in jets] for i in (j,l))
    pair.append(mul(a,b)[:2])
print("two product jets", pair, "det", moddet(pair))
assert moddet(pair)==2
