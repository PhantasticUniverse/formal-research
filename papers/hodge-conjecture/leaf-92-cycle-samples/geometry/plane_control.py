"""Exact finite controls for the ordinary Fermat examples in GEOMETRIC.md."""
from itertools import combinations
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions")

def normal(q, m):
    # Coefficients in (1+x)^(q+1)/(1+m*x) modulo x^(q+1).
    c=1
    for j in range(1,q+1):
        c=comb(q+1,j)-m*c
    return c

def check(q,m):
    c=normal(q,m)
    assert c==sum(comb(q+1,j)*(-m)**(q-j) for j in range(q+1))
    assert (-1)**q*(m*c-1)==(m-1)**(q+1)>0
    return c

pairs=0
for q in range(2,13):
    for m in range(2,201):
        check(q,m)
        pairs+=1
    for e in range(101):
        assert comb(e+q,q)<=(e+1)**q
print("normal recurrence and positive period",pairs,"controls")
print("Hilbert bounds",11*101,"controls")
print("X_114 fourfold self-intersection",check(2,114),"period",114*check(2,114)-1)
# Packet labels in the period calibration. An individual simultaneous rotation
# on a paired coordinate pair fixes the corresponding projective plane.
for a in [(1,7,78,79,86,91),(1,13,43,72,103,110),(1,13,43,80,102,103)]:
    assert sum(a)%114==0
    assert all((i+j)%114 for i,j in combinations(a,2))
    print("no complementary pair",a)
