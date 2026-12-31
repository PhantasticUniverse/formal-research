"""Ordinary counts for the single marked cylinder. Arithmetic and degree checks."""
from math import gcd, prod
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("assertions required")
d=114
a=(1,25,43,57,102)
U=[s for s in range(d) if gcd(s,d)==1]
assert set(U)=={sign*pow(5,i,d)%d for sign in (1,-1) for i in range(18)}
assert pow(5,18,d)==1 and len({pow(5,i,d) for i in range(18)})==18
assert sorted({3*i%d for i in U})==[j for j in range(d) if gcd(j,d)==3]
print("5 and -1 generate the full group of", len(U),"units")
def ram(q,j):
    assert q in (114,38)
    return prod(p-1 if j%p==0 else -1 for p in (2,3,19) if q%p==0)
def coeff(A):
    w=[1]+[0]*(d-1)
    for i in A:
        w=[w[t]-w[t-i] for t in range(d)]
    return w
w=coeff(a)
u=[sum(w[t%38::38]) for t in range(d)]
assert (w[12],u[12])==(1,0) and (w[20],u[20])==(0,1)
for t in range(d):
    assert sum(ram(d,t-i)*w[i] for i in range(d))==d*w[t]-38*u[t]
    assert sum(ram(38,t-i)*w[i] for i in range(d))==38*u[t]
print("integral probes at 12,20",[(w[t],u[t]) for t in (12,20)])
for j in (1,3,19,38,39,57):
    print("shift",j,"multipliers",ram(d,j),ram(38,j))
assert [(ram(d,t),ram(38,t)) for t in (19,57,3)]==[(18,-18),(-36,-18),(2,1)]
W=coeff(a+(39,63,68,80,92))
assert sum(ram(d,i)*x for i,x in enumerate(W))==532
assert 9*532==4788
# Weighted cover bound
root=7**8*2*3**4*12**13
D=F(24**25,root)
b=2*24*24*d*D
E=2*24*d*b
mmax=19*(d-1)*E//(54*d**3)
gmax=1+(25*24-27)*D//2
emax=4788*mmax
print("degree cap ratio",D)
print("b cap",b)
print("m cap",mmax,"e cap",emax,"g1 cap",gmax)
print("sufficient precision",gmax+4*emax+1)
print("required count divisor",54*d**3)
assert mmax==6178067646112040 and emax==29580587889584447520
