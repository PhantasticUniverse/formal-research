"""Hankel obstruction for a single projected coordinate. Run with centres as argument."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(sys.argv[1]).resolve()) if len(sys.argv)>1 else str(Path(__file__).resolve().parent))
from curve_jets import seed, inverse, matvec, moddet
from differential import jac

if not __debug__:
    raise RuntimeError("assertions required")

# Base 2^32 integer encoding for u-polynomials through degree 24.
B = 2**32
N = 530
assert N*25*4**2 < B
def pack(row):
    return sum((a%5) << (32*i) for i,a in enumerate(row))

def unpack(poly):
    assert 0 <= poly < B**25
    return [((poly >> (32*i)) % B) % 5 for i in range(25)]

def reduce_poly(poly):
    return pack(unpack(poly))

def product(f,g,n):
    return reduce_poly(sum(f[i]*g[n-i] for i in range(n+1)))

def coeff(f, k):
    return [(p >> (32*k)) % B for p in f]

def quotient(f,g):
    z = pow(g[0],-1,5)
    out=[]
    for r,a in enumerate(f):
        out.append((a-sum(g[i]*out[r-i] for i in range(1,r+1)))*z%5)
    return out

def scalar_product(f,g):
    return [sum(f[i]*g[n-i] for i in range(n+1))%5 for n in range(N)]

def jets():
    A,b,C,Q = ([pack(s)] for s in seed[:4])
    A2,AC,A2C,AB,B5,C5,B2,B5A = ([] for _ in range(8))
    FA,FC,FQ,PA,PC,PQ = ([] for _ in range(6))
    inv = inverse(jac(seed))
    def update(n):
        for f,g,h in [(A2,A,A),(AC,A,C),(AB,A,b),(B2,b,b)]:
            f[n]=product(g,h,n)
        for f,g in [(B5,b),(C5,C)]:
            f[n]=pack([v if i==0 else 0 for v in unpack(g[n//5]) for i in range(5)][:25]) if n%5==0 else 0
        A2C[n]=product(A2,C,n)
        B5A[n]=product(B5,A,n)
        return reduce_poly(product(A2C,A,n)+product(AB,C5,n)+product(A2,B5,n)+product(Q,Q,n)+product(b,C,n))
    def apply(n):
        return reduce_poly(product(FA,PA,n)+product(FC,PC,n)+product(FQ,PQ,n))
    def solve(rhs):
        w=matvec(inv,unpack(rhs))
        return pack(w[:8]),pack(w[8:12]),pack(w[12:])
    for n in range(N):
        for p in (A2,AC,A2C,AB,B5,C5,B2,B5A,FA,FC,FQ,PA,PC,PQ):
            p.append(0)
        if n:
            b.append(int(n==1))
            for p in (A,C,Q):
                p.append(0)
            A[n],C[n],Q[n]=solve(4*update(n))
        assert update(n)==0
        FA[n]=reduce_poly(3*A2C[n]+product(b,C5,n)+2*B5A[n])
        FC[n]=reduce_poly(product(A2,A,n)+b[n])
        FQ[n]=reduce_poly(2*Q[n])
        rhs=B*product(B2,C,n)
        PA[n],PC[n],PQ[n]=solve(rhs+4*apply(n))
        assert apply(n)==rhs
    t=scalar_product(coeff(PA,0),coeff(C,1))
    s=scalar_product(coeff(PC,0),coeff(A,1))
    return quotient([x-y for x,y in zip(t,s)], [2*x for x in coeff(Q,0)])

z=jets()
assert z[0]==4
log=quotient([(i+1)*x%5 for i,x in enumerate(z[1:])],z)
print("xi / d beta mod 5, first 12", z[:12])
for d in (20,19,18,17):
    r=13*d-1
    h=moddet([log[i:i+r] for i in range(r)])
    print("max degree",d,"size",r,"det mod 5",h)
    if h:
        break
assert h
