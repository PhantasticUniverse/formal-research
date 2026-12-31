"""Formal cotangent restrictions in characteristic five, on the marked lift."""
from fractions import Fraction
from itertools import permutations
from math import prod
if not __debug__: raise RuntimeError("assertions needed")
weights=(7,2,3,12,1)
rows=((3,0,1,0,0),(1,1,5,0,0),(2,5,0,0,0),(0,0,0,2,0),(0,1,1,0,19))
def sign(p):return (-1)**sum(v>w for i,v in enumerate(p) for w in p[i+1:])
def det(m):return sum(sign(p)*prod(r[j] for r,j in zip(m,p)) for p in permutations(range(len(m))))
assert all(sum(a*b for a,b in zip(row,weights))==24 for row in rows)
assert det(rows)==-2736
print("Euler-contracted logarithmic multiplier",Fraction(det(rows),24*114**4))
alpha=(1,25,43,57,102)
def ex(k):
    a=[k*i%114 for i in alpha]
    if not min(a) or sum(a)!=228:return None
    E=[sum(r*j for r,j in zip(a,col)) for col in zip(*rows)]
    assert all(x%114==0 and x>0 for x in E)
    assert sum((x//114-1)*w for x,w in zip(E,weights))==23
    return tuple(x//114-1 for x in E)
labels=[k for k in range(114) if ex(k)]
assert len(labels)==27
p=5
seed=[[int(x) for x in y] for y in ("24044032","401","3010","2141022013001","1")]
def rank(A):
    A=[list(row) for row in A]
    r=0
    piv=[]
    for j in range(len(A[0])):
        k=next((i for i in range(r,len(A)) if A[i][j]%p),None)
        if k is None:continue
        piv.append(j)
        A[k],A[r]=A[r],A[k]
        fac=pow(A[r][j],-1,p)
        A[r]=[(a*fac)%p for a in A[r]]
        for i in range(len(A)):
            if i!=r and (u:=A[i][j]%p):
                A[i]=[(x-u*y)%p for x,y in zip(A[i],A[r])]
        r+=1
    return piv,A
def moddet(rows):
    a=[list(row) for row in rows]
    det=1
    n=len(a)
    assert all(len(row)==n for row in a)
    for j in range(n):
        k=next((i for i in range(j,n) if a[i][j]%p),None)
        if k is None:return 0
        if k!=j:
            a[k],a[j]=a[j],a[k]
            det=-det
        det=det*a[j][j]%p
        for i in range(j+1,n):
            fac=a[i][j]*pow(a[j][j],-1,p)%p
            a[i]=[(x-fac*y)%p for x,y in zip(a[i],a[j])]
    return det
def inverse(m):
    n=len(m)
    piv,rref=rank([list(row)+[int(i==j) for j in range(n)] for i,row in enumerate(m)])
    assert piv==list(range(n))
    return [r[n:] for r in rref]
def dot(a,b):return sum(x*y for x,y in zip(a,b))%p
def matvec(m,v):return [dot(row,v) for row in m]
def add(a,b):return [(x+y)%p for x,y in zip(a,b)]
def pmul(a,b):
    out=[0]*25
    for i,c in enumerate(a):
        if c:
            for j,v in enumerate(b):
                if v:out[i+j]+=c*v
    return [c%p for c in out]
def pad(x):return x+[0]*(25-len(x))
def solve(N):
    terms=[[pad(r)] for r in seed]
    cache={}
    def mon(e,r):
        key=(e,r)
        if key not in cache:
            j=next((i for i,v in enumerate(e[:4]) if v),None)
            if j is None:v=pad([int(r==0)])
            else:
                e1=list(e);e1[j]-=1;e1=tuple(e1)
                v=pad([])
                for h in range(r+1):v=add(v,pmul(terms[j][h],mon(e1,r-h)))
            cache[key]=v
        return cache[key]
    def gradients(r):
        g=[]
        for i in range(5):
            s=pad([])
            for row in rows:
                if row[i]:
                    e=list(row);e[i]-=1
                    s=add(s,[row[i]*x for x in mon(tuple(e),r)])
            g.append(s)
        return g
    def residual(r):return [sum(v)%p for v in zip(*(mon(e,r) for e in rows))]
    assert not any(residual(0))
    idx=[(j,l) for j in (0,2,3) for l in range(weights[j]+1)]
    g0=gradients(0)
    jac=list(zip(*[([0]*l+g0[j])[:25] for j,l in idx]))
    assert moddet(jac)==4
    inv=inverse(jac)
    for r in range(1,N):
        for j in range(5):terms[j].append(pad([int(j==1 and r==1)]))
        v=matvec(inv,[-e for e in residual(r)])
        for (j,l),x in zip(idx,v):terms[j][r][l]=x
        for key in list(cache):
            if key[1]==r:del cache[key]
        assert not any(residual(r))
    def chosen(r):
        g=gradients(r)
        cols=[([0]*l+g[j])[:24] for j in range(5) for l in range(weights[j])]
        return cols
    full=[chosen(r) for r in range(N)]
    def chosen_matrix(r):return full[r][:23]+[mon(ex(1),r)[:24]]
    mats=[chosen_matrix(r) for r in range(N)]
    assert moddet(mats[0])==2 and moddet(mats[0][:23]+[mon(ex(3),0)[:24]])==3
    mi=inverse(mats[0])
    lam=[]
    out=[]
    for r in range(N):
        rhs=[0]*23+[int(r==0)]
        for j in range(1,r+1):
            rhs=add(rhs,[-x for x in matvec(mats[j],lam[r-j])])
        lam.append(matvec(mi,rhs))
        # Check every twisted gradient column, including the two omitted ones.
        for i in range(25):
            assert sum(dot(lam[j],full[r-j][i]) for j in range(r+1))%p==0
        val=[]
        for k in labels:
            val.append(sum(dot(lam[j],mon(ex(k),r-j)) for j in range(r+1))%p)
        out.append(val)
    assert [v[0] for v in out]==[1]+[0]*(N-1)
    assert out[0][1]==4
    piv,_=rank(list(zip(*out)))
    print("labels",labels)
    print("initial scalar values",out[0])
    print("rank and pivots",len(piv),piv)
    return out
if __name__=="__main__":
    out=solve(27)
    print("determinant of first 27 Taylor rows mod 5",moddet(out))
    assert moddet(out)==4
