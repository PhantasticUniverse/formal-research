"""Finite etale-point checks for both residual counts. Integers a+5b denote a+b*i, i^2=2 in F25."""
from itertools import permutations, product
from math import prod
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("assertions required")
sys.path.insert(0, str(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent))
from curve_jets import seed, inverse, matvec, moddet
from differential import jac, residual

def add(x,y):
    return (x%5+y%5)%5+5*((x//5+y//5)%5)
def mul(x,y):
    a,b=x%5,x//5
    c,d=y%5,y//5
    return (a*c+2*b*d)%5+5*((a*d+b*c)%5)
def total(v):
    s=0
    for x in v:s=add(s,x)
    return s
def times(v):
    s=1
    for x in v:s=mul(s,x)
    return s
def power(x,n):
    r=1
    while n:
        if n%2:r=mul(r,x)
        x=mul(x,x)
        n//=2
    return r
def div(x,y):
    assert y
    return mul(x,power(y,23))
assert all(power(i,24)==1 for i in range(1,25))
def plus(x,y):return [add(a,b) for a,b in zip(x,y)]
def minus(x,y):return [add(a,mul(4,b)) for a,b in zip(x,y)]
def scale(x,t):return [mul(t,a) for a in x]
def dot(x,y):return total(mul(a,b) for a,b in zip(x,y))
def det(M):
    n=len(M)
    return total(mul(4**(sum(a>b for i,a in enumerate(p) for b in p[i+1:])%2),
                     times(M[i][p[i]] for i in range(n))) for p in permutations(range(n)))
def rank4(M):
    return any(det([row[:i]+row[i+1:] for row in M]) for i in range(5))
def fermat(x):return total(power(i,114) for i in x)
def grad(x):return [mul(4,power(i,113)) for i in x]
def jet():
    assert moddet(jac(seed))==4
    moved=[row[:] for row in seed]
    moved[1][0]+=5
    rhs=[(x-y)//5 for x,y in zip(residual(seed),residual(moved))]
    v=matvec(inverse(jac(seed)),rhs)
    return [v[:8],[1,0,0],v[8:12],v[12:]]
def prepared(u,e):
    def val(f):return sum(x*u**i for i,x in enumerate(f))%5
    r=[val(f) for f in seed[:4]]
    A,B,C,Q=r
    terms=[A**3*C,A*B*C**5,A**2*B**5,Q**2,B*C]
    assert not sum(terms)%5 and all(x%5 for x in terms)
    m=((3,0,1,0),(1,1,5,0),(2,5,0,0),(0,0,0,2),(0,1,1,0))
    deriv=[[val([i*x for i,x in enumerate(f)][1:]) for f in seed[:4]], [val(f) for f in jet()]]
    logarithmic=[[sum(j*d*pow(t,-1,5) for j,d,t in zip(row,p,r))*pow(114,-1,5)%5 for row in m]
                 for p in deriv]
    lists=[[j for j in range(1,25) if power(j,114)==t%5] for t in terms]
    target=mul(e,A*B**3*C**2*Q%5)
    for x in product(*lists):
        if times(power(i,w) for i,w in zip(x,(1,25,43,57,102)))==target:
            vectors=[[mul(a,b) for a,b in zip(x,row)] for row in logarithmic]
            assert not fermat(x) and all(dot(grad(x),v)==0 for v in vectors)
            yield list(x),*vectors

def trial(e):
    y=[1]*5
    assert not fermat(y)
    def allowed(x):
        return (fermat(plus(x,y)) and dot(grad(x),y) and dot(grad(y),x))
    def at(x,dx):
        return minus(dx,scale(x,div(dot(grad(y),dx),dot(grad(y),x))))
    for x,xu,xb in prepared(0,1):
        if not allowed(x):continue
        for z,zv,zb in prepared(2,e):
            if not allowed(z):continue
            v=[y,at(x,xu),at(z,zv),minus(at(x,xb),at(z,zb))]
            if rank4(v):
                assert all(dot(grad(y),i)==0 for i in v)
                return x,z,plus(x,y),plus(z,y)
    raise RuntimeError("no rank witness")
rho=next(i for i in range(1,25) if power(i,6)==1 and power(i,3)!=1 and power(i,2)!=1)
print("encoded sixth root",rho)
for j in (19,57):
    x,z,p,q=trial(power(rho,j//19))
    print("j",j,"x",x,"z",z,"centres",p,q,"rank 4 in affine tangent")
print("two local witnesses only, no global cardinality")
