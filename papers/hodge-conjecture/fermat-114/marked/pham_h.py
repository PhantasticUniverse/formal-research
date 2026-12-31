"""Independent numerical cross-check of the simultaneous sign convention.
Usage: python3 pham_h.py ../marked/h.csv [decimal precision]. Requires mpmath.
All powers of positive real numbers are positive real.
"""
from pathlib import Path
from sys import argv
from csv import reader
from fractions import Fraction
from math import gcd
import mpmath as mp

if not __debug__:
    raise RuntimeError("enable assertions")
mp.mp.dps = int(argv[2]) if len(argv)>2 else 150
assert mp.mp.dps >= 50
def exact(s):
    a=Fraction(s)
    return mp.mpf(a.numerator)/a.denominator

d=114
a=(1,25,43,57,102)
b=(39,63,68,80,92)
eps=mp.expjpi(mp.mpf(1)/d)
zeta=eps**2
idx=[k for k in range(d) if gcd(k,d)==1 and sum(x*k%d for x in a)==2*d]
with Path(argv[1]).open() as fp:
    names,*rows=reader(fp)
assert [int(r[0]) for r in rows]==idx and len(rows)==18

def w(A):
    return mp.fprod(1-zeta**i for i in A)

def D(A):
    # Constant slot first. Use the four-variable simplex integral
    # and residue at r=1 before applying reflection.
    assert sum(A)==2*d
    x=mp.mpf(A[0])/d
    ray=mp.fprod((1-zeta**j)*mp.gamma(mp.mpf(j)/d) for j in A[1:])
    return -eps**A[0]*ray*(1-x)/(d**4*mp.gamma(2-x))

def base(name):
    if name.startswith("s"):
        return 2*mp.sinpi(mp.mpf(name[1:])/d)
    return mp.mpf(name)

errors=[]
def compare(x,y):
    errors.append(abs(x/y-1))
    assert errors[-1] < 10**(-mp.mpf(mp.mp.dps-10))

for row in rows:
    k,j=map(int,row[:2])
    assert (-17*k)%d==j
    r,factor=map(exact,row[2:4])
    A=[i*k%d for i in a]
    B=[i*k%d for i in b]
    C=[d-i for i in B]
    # Fourier coefficient of the complete integral mixed sum.
    coeff=mp.fsum((zeta**(-k*(n+76))-zeta**(-k*(n+38)))*zeta**(k*n) for n in range(d))
    # Choose the simultaneous sign by taking +w_A/d^4 and +6d^3.
    direct=coeff*(6*d**3)*D(C)*w(A)/(d**4*D(A)*r)
    H=mp.fprod(mp.gamma(mp.mpf(x)/d) for x in A+B)/(2*mp.pi)**5
    gamma=(6 if k%3==1 else -6)*mp.sqrt(3)/(H*r)
    radical=mp.fprod(base(n)**exact(l) for n,l in zip(names[4:],row[4:],strict=True))
    compare(radical,H)
    compare(direct,gamma)
    compare(direct,factor*mp.sqrt(3)/radical)
    print(f"{k:3d} {j:3d}",mp.nstr(direct.real,28))
print("digits",mp.mp.dps,"tests",len(errors),"max relative discrepancy",mp.nstr(max(errors),6))
