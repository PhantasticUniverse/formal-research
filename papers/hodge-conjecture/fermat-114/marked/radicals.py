"""The 18 Abel right sides up to a single simultaneous sign. No floating inputs."""
from fractions import Fraction as Q
from math import gcd
from collections import defaultdict
import csv
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")
a=(1,25,43,57,102)
b=(39,63,68,80,92)
d=114
tags=['2','3','19']+['s'+str(i) for i in range(1,57)]
rows={}
def reduce_row(L):
    u=defaultdict(Q)
    for k,v in L:
        u[k]+=v
    for k,w in rows.items():
        c=u.get(k,0)
        if c:
            for j,v in w.items():
                u[j]-=c*v
    return {k:v for k,v in u.items() if v}
def add(L):
    w=reduce_row(L)
    i=max((k for k in w if isinstance(k,int)),default=None)
    if i:
        rows[i]={j:v/w[i] for j,v in w.items()}
for j in range(1,58):
    add([(j,1),(d-j,1),('s'+str(j) if j<57 else '2',1)])
for p in (2,3,19):
    for j in range(1,d//p):
        add([(j+h*d//p,1) for h in range(p)]+[(j*p,-1),(str(p),Q(p*j,d)-Q(1,2))])
assert len(rows)==95
writer=csv.writer(sys.stdout,lineterminator='\n')
writer.writerow(['k','j','r','h_over_sqrt3_times_H']+tags)
count=0
scale=Path(__file__).with_name('scale.log').read_text().splitlines()
for line in scale:
    k,j,_,r=line.split()
    k,j,r=int(k),int(j),Q(r)
    assert gcd(k,d)==1 and j==(-17*k)%d
    A,B=([k*i%d for i in w] for w in (a,b))
    assert sum(A)==2*d and sum(B)==3*d
    reduced=reduce_row([(e,1) for e in A+B])
    assert set(reduced)<=set(tags)
    factor=(6 if k%3==1 else -6)/r
    writer.writerow([k,j,r,factor]+[reduced.get(t,0) for t in tags])
    count+=1
assert count==18
