"""Exact arithmetic controls, Python 3.10+. The marked curve's scalar is not input."""
from fractions import Fraction as Q
from math import gcd
import sys
from pathlib import Path as SourcePath
sys.path.insert(0, str(SourcePath(__file__).resolve().parent))
from mixed_probe import A,B,D,G,h,units,support,trace,table,echo,recover

if not __debug__:
    raise RuntimeError('keep the assertions enabled')

def age(w,k):
    residues=[k*j%D for j in w]
    assert all(residues) and sum(residues)%D==0
    return sum(residues)//D

def sep(w,k):
    ans=Q(0)
    for i in w:
        r=k*i%D
        t=gcd(r,D)
        if t in (1,2):ans+=Q((4//t)*(1 if (r//t)%3==1 else -1),9)
    return ans

signatures={k:tuple(age(A,u*k) for u in units) for k in support(A)}
assert len(set(signatures.values()))==len(signatures)==54
assert set(signatures)==set(units)|{3*u%D for u in units}
assert all(age(A,u)+age(B,u)==5 for u in units)
words=(A+B,(1,7,78,79,86,91),(1,13,43,72,103,110),(1,13,43,80,102,103))
assert all(sep(w,u)==(2 if u%3==1 else -2) for u in units for w in words)
print('54 distinct first signatures. Complementary ages at 36 units. All 144 separator signs checked.')

def point(i):
    return [int(k==i%D) for k in range(D)]
def add(*s):return [sum(r) for r in zip(*s)]
def scale(c,v):return [c*x for x in v]
def mul(u,v):
    return [sum(a*v[(k-i)%D] for i,a in enumerate(u) if a) for k in range(D)]
def tr(v,k=0):
    return sum(x*trace(j+k) for j,x in enumerate(v))
def power_sums_to_coefficients(p):
    # c_k = (-1)^k e_k. The polynomial is t^18 + c_1 t^17 + ... + c_18.
    coeff=[1]
    for k in range(1,19):
        v=-sum(coeff[k-i]*p[i-1] for i in range(1,k+1))
        assert v%k==0
        coeff.append(v//k)
    return coeff
def adjunct(lam):
    v=point(0)
    p=[]
    for _ in range(18):
        v=mul(v,lam)
        assert tr(v)%2==0
        p.append(tr(v)//2)
    c=power_sums_to_coefficients(p)
    assert c[18]>0
    y=scale(-1,point(0))
    for a in c[1:18]:y=add(mul(lam,y),scale(-a,point(0)))
    prod=mul(y,lam)
    # Trace against a power basis determines the element of Q(zeta_114).
    assert all(tr(prod,j)==c[18]*trace(j) for j in range(36))
    return c[18]

def sample(tag,S):
    lam=scale(D**3,S)
    g=lambda k:sum(v*G[(k+j)%D] for j,v in enumerate(lam))
    b=lambda k:Q(-6,D**4)*(g(-k)-2*g(19-k))
    e=Q(9,D**3)*g(0)
    assert e>0 and e%D==0
    assert b(38)==e/D and b(76)==-e/D and b(0)==0
    assert all(b(i)==-b(-i) and D*(b(i+76)-b(i+38))==Q(-18,D**3)*g(i) for i in range(D))
    assert D*(b(76)-b(38))==-2*e
    if tag=='scalar':assert list(map(b,range(D)))==table()
    _,read,extra=recover([b(-6*i+i) for i in range(37)])
    assert extra==0 and all(D**4*tr(read,j)==6*tr(lam,j) for j in range(36))
    norm=adjunct(lam)
    print('Model',tag,'degree',e,'rows 76,38',b(76),b(38),
          'square',-2*e,'norm/d^54',Q(norm,D**54))
sample('scalar',point(0))
sample('nonconstant',add(scale(3,point(0)),point(1),point(-1)))

# Verify the sign identity D^2 = -2 deg for the universal lattice matrix:
# both sides are quadratic, so basis vectors and their pairwise sums suffice.
def J(i,j):return (1 if i%2==0 else -1) if j==i^1 else 0
def check(F):
    # Matrices of f_* and the cross term F^t J on lattice coordinates.
    m,n=len(F),len(F[0])
    X=[[sum(F[k][i]*J(k,j) for k in range(m)) for j in range(m)] for i in range(n)]
    deg=sum(F[r][i]*F[r+1][i+1]-F[r][i+1]*F[r+1][i] for r in range(0,m,2) for i in range(0,n,2))
    square=-sum(X[i][j]*X[i^1][j^1]*J(i,i^1)*J(j,j^1) for i in range(n) for j in range(m))
    assert square==-2*deg
for i in range(24):
    for j in range(i+1):
        check([[int(4*a+b==i or 4*a+b==j) for b in range(4)] for a in range(6)])
print('Intersection-sign check on all 300 quadratic coefficients for a 6 by 4 test matrix.')
print('Both scalar choices are arithmetic controls. No measured curve data enter.')
