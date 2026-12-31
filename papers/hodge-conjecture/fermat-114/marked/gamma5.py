"""Predict Cartier ratios from signed Gamma products, eliminating radicals first."""
from fractions import Fraction as Q
from pathlib import Path
from math import gcd
from collections import Counter
import sys,csv
if not __debug__:raise RuntimeError('turn on assertions')
d=114
basis=list(range(2,39,2))+[57]
order=list(range(1,d))+[-j for j in range(1,58) if j not in basis]
def S(j):return -min(j,d-j)
pr={2:{S(57):1},3:{S(38):2},19:{S(6*i):2 for i in range(1,10)}}
piv={}
def add(r,s,c):
    for k,w in s.items():
        r[k]=r.get(k,Q(0))+c*w
        if not r[k]:del r[k]
def red(r):
    for k,row in piv.items():
        if k in r:add(r,row,-r[k])
    return r
def put(r):
    red(r)
    for k in order:
        if k in r:
            piv[k]={a:Q(x,r[k]) for a,x in r.items()}
            return
    assert not any(r.values())
for j in range(1,58):put(Counter([j,d-j,S(j)]))
for l in (2,3,19):
    for j in range(1,d//l):
        V=list(range(j,d,d//l))
        r=Counter(V);add(r,{l*j:1},-1);add(r,pr[l],Q(l*j,d)-Q(1,2))
        put(r)
        r=Counter(map(S,V));add(r,{S(l*j):1},-1);put(r)
assert len(piv)==132
A=(1,25,43,57,102);B=(39,63,68,80,92)
K=[k for k in range(d) if gcd(k,d)==1 and sum(z*k%d for z in A)==2*d]
def H(k):return Counter(z*k%d for z in A+B)
# Phi_228(X)=(X^76-X^38+1)/(X^4-X^2+1)
z=[0]*77;z[0],z[38],z[76]=1,-1,1
f=[0]*73
for i in reversed(range(73)):
    f[i]=z[i+4]
    for j,b in [(0,1),(2,-1),(4,1)]:z[i+j]-=f[i]*b
assert not any(z)
unit=[1]+[0]*71
def mul(x,y):
    v=[0]*143
    for i,b in enumerate(x):
        if b:
            for j,c in enumerate(y):v[i+j]+=b*c
    for i in reversed(range(71)):
        if v[i+72]%5:
            a=v[i+72]%5
            for j,c in enumerate(f):v[i+j]-=a*c
    return [a%5 for a in v[:72]]
def pow5(x,k):
    b=unit
    while k:
        if k%2:b=mul(b,x)
        k//=2
        if k:x=mul(x,x)
    return b
eps=[0,1]+[0]*70
assert pow5(eps,228)==unit
s={j:[(x-y)%5 for x,y in zip(pow5(eps,(j-57)%228),pow5(eps,(-j-57)%228))] for j in basis}

r={}
with open(sys.argv[1]) as raw:
    rows=csv.reader(raw)
    header=next(rows)
    assert header[4:]==['2','3','19']+['s'+str(i) for i in range(1,57)]
    for row in rows:
        k=int(row[0])
        assert len(row)==len(header) and k not in r and int(row[1])==(-17*k)%d
        r[k]=Q(row[2])
        assert r[k].numerator%5 and r[k].denominator%5
        assert Q(row[3])==6*(1 if k%3==1 else -1)/r[k]
        y=H(k)
        for m,x in zip(pr,row[4:7]):add(y,pr[m],-Q(x))
        for i,x in enumerate(row[7:],1):add(y,{S(i):1},-Q(x))
        assert not red(y)
assert sorted(r)==K
def qmod(x):return x.numerator*pow(x.denominator,-1,5)%5
rat={}
for k in K:
    l=k*pow(5,-1,d)%d
    if l not in K:continue
    h={}
    add(h,H(l),5);add(h,H(k),-1);red(h)
    assert all(-j in basis and a.denominator==1 for j,a in h.items()),h
    num=den=unit
    for j,a in h.items():
        if a>0:num=mul(num,pow5(s[-j],int(a)))
        else:den=mul(den,pow5(s[-j],-int(a)))
    y,=[y for y in range(1,5) if num==[y*x%5 for x in den]]
    chi=lambda x:1 if x%3==1 else -1
    frac=Q(chi(k),chi(l)*6**4*9)*r[l]**5/r[k]
    rat[k]=qmod(frac)*y%5
    print(k,l,'H_l^5/H_k',y,'r_l^5/r_k',qmod(r[l]**5/r[k]),'predicted',rat[k])
assert len(rat)==14
actual={int(v[0]):tuple(map(int,v[1:5])) for line in Path(sys.argv[2]).read_text().splitlines()
        if (v:=line.split()) and v[0].isdigit() and len(v)>5 and v[5]=='first'}
assert actual.keys()==rat.keys()
for k,(l,b,c,rho) in actual.items():
    assert (5*l-k)%d==0 and c*pow(b,-1,5)%5==rho==rat[k]
assert all((-x)%5!=x for x in rat.values())
print('All 18 Gamma expansions and 14 directed Cartier ratios match.')
