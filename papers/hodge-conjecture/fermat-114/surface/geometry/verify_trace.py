"""Exact arithmetic checks for TRACE.md. Python 3.9+ standard library."""
from fractions import Fraction as Q
from math import gcd, prod

d = 114
rows = [
    ((1,7,78,79,86,91),13,(0,3,5,1,2,4), (13,1,43), (23,12,22)),
    ((1,13,43,72,103,110),1,tuple(range(6)), (1,13,43), (42,11,4)),
    ((1,13,43,80,102,103),1,tuple(range(6)), (1,13,43), (34,12,11)),
    ]

def mul(a, r):
    return tuple(r*x % d for x in a)

def hol(a):
    return {r:mul(a,r) for r in range(1,d,2)
            if min(mul(a,r)) > 0 and sum(mul(a,r)) == d//2}

def add_linear(*args):
    return tuple(sum(n*x for (n,_),x in zip(args,c)) for c in zip(*(a for _,a in args)))

for j,(a,m,order,p,q) in enumerate(rows):
    assert gcd(m,d) == gcd(*p,d) == gcd(*q,d) == 1
    assert sorted(order) == list(range(6))
    assert tuple(m*a[i]%d for i in order) == p + mul(q,-1)
    assert sum(p)==sum(q)==d//2
    sign = (-1)**sum(x>y for i,x in enumerate(order) for y in order[i+1:])
    assert sign == (-1 if j==0 else 1)
    P,R=hol(p),hol(q)
    left, right=P.keys()-R.keys(),R.keys()-P.keys()
    print('packet',j,'sign',sign,'P only',sorted(left),'Q only',sorted(right))
    assert P.keys() & R.keys() == ({1,11,3} if j==1 else {1,11})
    assert {9,19,27} <= left
    assert add_linear((1,P[9]),(1,P[19]),(-1,P[27])) == p
    assert 9+19-27==1
    if j!=1:
        assert {21,105} <= right
        assert add_linear((1,R[21]),(2,R[105])) == add_linear((3,q))
        assert (21+2*105 - 3) % d == 0
    # Undo the powers of U,V in each trace, using only integer exponents.
    for r,e in P.items():
        assert add_linear((r,p),(-d,tuple(r*x//d for x in p)))==e

# Calibrate by paired planes x_i = eps^-1 x_{3+i} for untwisted F.
# In paired order with f=x-lambda*y and g=(x^d+y^d)/f,
# [x^(d-p-1)y^(p-1)] det Jac(f,g)=d lambda^p.
# Undoing the shuffle has sign -1. Work in powers of eps, order 2d.
for n in (6,18,d):
    # g=sum_{k=0}^{n-1} lambda^k x^{n-1-k} y^k. Assemble
    # det Jac = g_y + lambda*g_x, in each of three slot pairs.
    phase = (2*n-1,3,7)
    coeff=[]
    for h in phase:
        table={}
        for k in range(n):
            for t,value in ((k,k),(k+1,n-1-k)):
                if value:
                    key=(t,h*t%(2*n))
                    table[key]=table.get(key,0)+value
        coeff.append(table)
    count=0
    for a in range(1,n//2):
        for b in range(1,n//2-a):
            marks = (a,b,n//2-a-b)
            if gcd(n,*marks)!=1:
                continue
            terms=[[ (k,v) for (t,k),v in tab.items() if t==j]
                   for j,tab in zip(marks,coeff)]
            assert all(len(x)==1 for x in terms)
            det_phase=(n + sum(x[0][0] for x in terms))%(2*n)
            W_phase=sum(h*t for h,t in zip(phase,marks))%(2*n)
            assert det_phase==(n+W_phase)%(2*n)
            assert Q(prod(x[0][1] for x in terms),2*n**6)*n**2 == Q(1,2*n)
            count+=1
    print('paired plane normalization',n,count,'primitive triples')
