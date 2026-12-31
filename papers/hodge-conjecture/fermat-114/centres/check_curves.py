"""Check the new constant-coefficient polynomial curve and the valuation identities."""
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions required")

# Coefficients ordered by ascending degree.
a,b,c,y = seed = tuple([int(d) for d in t] for t in
    ("24044032", "401", "3010", "2141022013001"))


def mul(*polys):
    out = [1]
    for p in polys:
        nxt = [0] * (len(out)+len(p)-1)
        for i,x in enumerate(out):
            for j,z in enumerate(p):
                nxt[i+j] += x*z
        out=nxt
    return out


def residual(ps):
    a,b,c,y = ps
    out = [0]*25
    for p in [mul(a,a,a,c),mul(a,b,c,c,c,c,c),mul(a,a,b,b,b,b,b),mul(y,y),mul(b,c)]:
        for j,x in enumerate(p):
            out[j]+=x
    return out


def reduce5(matrix):
    m=[list(row) for row in matrix]
    rows,columns=len(m),len(m[0])
    k,det=0,1
    piv=[]
    for j in range(columns):
        pivot=next((i for i in range(k,rows) if m[i][j]%5),None)
        if pivot is None: continue
        if pivot!=k:
            m[k],m[pivot]=m[pivot],m[k]
            det=-det
        det=(det*m[k][j])%5
        u=pow(m[k][j],-1,5)
        m[k]=[x*u%5 for x in m[k]]
        for i in range(k+1,rows):
            m[i]=[(x-v*m[i][j])%5 for x,v in zip(m[i],m[k])]
        piv.append(j)
        k+=1
    return piv,det%5


assert [len(p) for p in seed]==[8,3,4,13]
r=residual(seed)
assert all(x%5==0 for x in r)
print("25 coefficients vanish modulo 5")
cols=[]
for i in (0,2,3):
    for j in range(len(seed[i])):
        q=[p[:] for p in seed]
        q[i][j]+=5
        diff=[v-w for v,w in zip(residual(q),r)]
        assert all(t%5==0 for t in diff)
        cols.append([t//5 for t in diff])
piv,det=reduce5(cols)
assert piv==list(range(25)) and det==4
print("Jacobian retaining A,C,Y, rank",len(piv),"det mod 5",det)
assert all(p[0]%5 for p in seed)
assert b[1]==0 and (-a[1])%5==1
print("Evaluation at zero",tuple(p[0] for p in seed),"(A,B) minor in (B0,u) mod 5",(-a[1])%5)
logs=[]
for i,p in enumerate(seed):
    derivative=[j*x for j,x in enumerate(p)][1:]
    logs.append(mul(derivative,*(q for j,q in enumerate(seed) if i!=j)))
piv,det=reduce5(logs)
assert len(piv)==4
print("Logarithmic derivatives after clearing product, powers",piv,"minor mod 5",det)
powers=((3,0,1,0),(1,1,5,0),(2,5,0,0),(0,0,0,2),(0,1,1,0))
# Direct 5x5 determinant
from itertools import permutations
from math import prod
det=sum((-1)**sum(v>w for i,v in enumerate(p) for w in p[i+1:])*
        prod((row+(1,))[j] for j,row in zip(p,powers)) for p in permutations(range(5)))
assert abs(det)==114
print("Absolute affine exponent determinant",abs(det))
count=0
for deg in product(range(8),range(3),range(4),range(13)):
    heights=[sum(x*y for x,y in zip(m,deg)) for m in powers]
    assert max(heights)>=sum(deg)
    if max(heights)==sum(deg): assert deg in [(0,0,0,0),(7,2,3,12)]
    count+=1
print("Infinity inequality checked for all",count,"degree profiles")

# Immersion, base ideal and smoothness at the infinite point.
assert all(p[0]%5 for p in seed)
assert all(sum(x*r**j for j,x in enumerate(p))%5 for p in (a,c) for r in (1,-1))
assert sum(x*(-3)**(j//2) for j,x in enumerate(a) if j%2==0)%5==2
assert sum(x*(-3)**(j//2) for j,x in enumerate(a) if j%2==1)%5==3
assert ((-2*pow(3,-1,5))**2+3)%5
# Use the resultant with A leading a unit. C may lose a leading term modulo 5.
assert all(p[-1]%5 for p in (a,b,y)) and a[1]%5
print("A,B,C pairwise coprime; A7 B2 Y12 and A'(0) units mod 5")

full = tuple(m+(19 if j==4 else 0,) for j,m in enumerate(powers))
weights=(7,2,3,12,1)
assert all(sum(v*w for v,w in zip(m,weights))==24 for m in full)
assert sum(weights)==25
# Jacobian of the homogeneous polynomial restricted to the marked line,
# twisted by -1. Columns include the weight-one g direction.
gradient=[]
ambient=(*seed,[1])
for j,w in enumerate(weights):
    for i in range(w):
        p=[p[:] for p in ambient]
        p[j][i]+=5
        out=[0]*25
        for m in full:
            term=mul(*(q for q,h in zip(p,m) for _ in range(h)))
            for l,v in enumerate(term):
                out[l]+=v
        diff=[(t-v)//5 for t,v in zip(out,r)]
        assert diff[24]==0
        gradient.append(diff[:24])
rows,det=reduce5(list(zip(*gradient)))
assert len(rows)==23
print("23 independent gradient columns, zero-based indices",rows)
for label in (1,3):
    alpha=[label*n%114 for n in (1,25,43,57,102)]
    assert sum(alpha)==228 and min(alpha)>0
    exponents=[]
    for col in zip(*full):
        k,z=divmod(sum(n*r for n,r in zip(col,alpha)),114)
        assert z==0 and k>0
        exponents.append(k-1)
    assert sum(n*w for n,w in zip(exponents,weights))==23
    m=mul(*(q for q,h in zip(ambient,exponents) for _ in range(h)))
    assert len(m)<=24
    cols=[gradient[i] for i in rows]+[m+[0]*(24-len(m))]
    piv,d=reduce5(cols)
    assert len(piv)==24 and d
    print("label",label,"exponents",exponents,"augmented determinant mod 5",d)

from math import gcd
from fractions import Fraction
detM=sum((-1)**sum(v>w for i,v in enumerate(p) for w in p[i+1:])*
        prod(row[j] for row,j in zip(full,p)) for p in permutations(range(5)))
assert detM==-24*114
constant=Fraction(detM,24*114**4)
print("Ambient torus determinant",detM,"log volume ratio",constant)
alpha=(1,25,43,57,102)
U=[u for u in range(114) if gcd(u,114)==1]
labels=[k for k in range(114) if all(k*j%114 for j in alpha)]
ages={k:tuple(sum(k*u*j%114 for j in alpha)//114 for u in U) for k in labels}
assert len(set(ages.values()))==len(labels)==54
assert {k%114 for t in (1,3) for k in [t*u for u in U]}==set(labels)
print("Distinct translated age signatures",len(set(ages.values())),"of",len(labels))
