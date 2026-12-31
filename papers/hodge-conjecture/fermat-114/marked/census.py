"""Degree 114. Exact meet in the middle, grouped by the sum of the first triple.
Python 3.10+, no external files or packages. Run with assertions enabled.
"""
from collections import Counter,defaultdict
import argparse
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb,factorial,gcd,prod
if not __debug__:raise RuntimeError("assertions required")
d=114
U=[u for u in range(1,d) if gcd(u,d)==1]
half=U[:18]
assert set(U)==set(half)|{d-u for u in half}
T=[[u*i%d for u in half] for i in range(d)]
beta=(1,25,39,43,57,63,68,80,92,102)
base=[(j,j+57,d-2*j,57) for j in range(1,29)]
base+=[(j,j+38,j+76,d-3*j) for j in range(1,10)]
base+=[beta]
def fold(w):
    a=Counter(w)
    return [a[i]-a[d-i] for i in range(1,57)]
def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
def mult(w):
    return factorial(len(w))//prod(factorial(x) for x in Counter(w).values())
def det(M):
    a=[list(v) for v in M]
    n=len(a)
    den=sign=1
    for j in range(n):
        i=next(i for i in range(j,n) if a[i][j])
        if i!=j:a[i],a[j]=a[j],a[i];sign*=-1
        x=a[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                a[i][k],r=divmod(x*a[i][k]-a[i][j]*a[j][k],den)
                assert not r
        den=x
    return den*sign
def minor(M,c):return [[v[j-1] for j in c] for v in M]
S=[[2*(u*j%d)-d for j in range(1,57)] for u in half]
R=list(map(fold,base))
assert all(not dot(x,v) for x in S for v in R)
J=[*range(2,38),39,40]
assert det(minor(R[:-1],J[:-1]))==1
assert det(minor(R,J))==-1
D=det(minor(S,[j for j in range(1,57) if j not in J]))
assert D
print('Signed age rank 18 via complementary minor',D)
print('Kernel row minors +1 and -1, integral kernel rank 38')
A=fold((*range(1,110,6),95))
B=fold((*range(2,111,6),76))
L=[2*a+b for a,b in zip(A,B)]
assert [dot(L,r) for r in R]==[0]*37+[9]
w=[0]+L+[0]+[-x for x in reversed(L)]
def score(xs):return sum(w[i] for i in xs)
assert score(beta)==9 and score((1,7,78,79,86,91))==9
assert score((23,41,64,66,71,77))==-9
assert all(w[u*i%d]==(1 if u%3==1 else -1)*w[i] for i in range(1,d) for u in U)
# Exhaustive 4-letter test. Each pair key fixes its score.
keys={}
for i,j in combinations_with_replacement(range(1,d),2):
    key=tuple(x+y for x,y in zip(T[i],T[j]))
    assert keys.setdefault(key,w[i]+w[j])==w[i]+w[j]
assert len(keys)==6003
print('Pair signatures',len(keys),'all balanced four-words have beta coefficient 0')
def triples(s):
    for i in range(1,min(d-1,s//3)+1):
        for j in range(max(i,s-i-(d-1)),min(d-1,(s-i)//2)+1):
            yield i,j,s-i-j
def inverse(M):
    n=len(M)
    a=[list(map(Fraction,row))+[Fraction(i==j) for j in range(n)] for i,row in enumerate(M)]
    for j in range(n):
        k=next(k for k in range(j,n) if a[k][j])
        a[j],a[k]=a[k],a[j]
        a[j]=[v/a[j][j] for v in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:a[i]=[x-a[i][j]*y for x,y in zip(a[i],a[j])]
    assert all(v.denominator==1 for row in a for v in row)
    return [list(map(int,row[n:])) for row in a]
I=inverse(minor(R,J))
assert [[dot(row,v) for v in zip(*I)] for row in minor(R,J)]==[
    [int(i==j) for j in range(38)] for i in range(38)]
letter={}
for i in range(1,d):
    h=min(i,d-i)
    letter[i]=[x if i<57 else -x for x in I[J.index(h)]] if h in J else [0]*38
pairs=Counter();factors=Counter();lengths=Counter()
def reconstruct(v,c):
    coeff=list(map(sum,zip(*(letter[j] for j in v))))
    assert coeff[-1]==c
    # Use the opposite word for a negative coefficient. Keep actual
    # letter counts (including 57), rather than checking folded vectors.
    delta=Counter(v)
    for word,n in zip(base,coeff):
        if n:
            for j in word:delta[j if n>0 else d-j]-=abs(n)
    assert not delta[57]%2
    for j in list(delta):assert delta[j]==delta[d-j]
    plus=sum(x for x in delta.values() if x>0)//2
    minus=-sum(x for x in delta.values() if x<0)//2
    t=sum(map(abs,coeff))
    assert 4*t+6*abs(c)+2*plus==len(v)+2*minus
    pairs[c]=max(pairs[c],plus)
    factors[c]=max(factors[c],t)
    lengths[c]=max(lengths[c],len(v)+2*minus)
    return coeff,delta
ordered,sorted_words,reweighted=Counter(),Counter(),Counter()
by_gcd=Counter()
sorted_gcd=Counter()
exceptional=set()
ntriple=nkeys=largest=0
for s in range(3,3*(d-1)+1):
    buckets=defaultdict(list)
    for a in triples(s):
        key=tuple(x+y+z for x,y,z in zip(*(T[i] for i in a)))
        buckets[key].append(a)
        ntriple+=1
    nkeys+=len(buckets)
    for group in buckets.values():
        largest=max(largest,len(group))
        # Ordered count by first and negated last triples. Independent
        # permutations within each triple include repeats with their true weights.
        by_score=Counter()
        for a in group:by_score[score(a)]+=mult(a)
        for x,m in by_score.items():
            for y,n in by_score.items():
                c,r=divmod(x-y,9)
                assert not r
                ordered[c]+=m*n
        # Globally sorted word, cut between the third and fourth letters.
        if s>171:continue
        for a in group:
            for b in group:
                if a[2]+b[2]>d:continue
                v=a+(d-b[2],d-b[1],d-b[0])
                c,r=divmod(score(v),9)
                assert not r
                reconstruct(v,c)
                sorted_words[c]+=1
                by_gcd[gcd(d,*v)]+=mult(v)
                sorted_gcd[gcd(d,*v)]+=1
                reweighted[c]+=mult(v)
                if c:
                    assert v not in exceptional
                    exceptional.add(v)
assert ntriple==comb(115,3)
assert ordered==reweighted
print('Triples',ntriple,'distinct signatures',nkeys,'largest bucket',largest)
print('coefficient  lambda  sorted   ordered')
for c in sorted(ordered):print(c,2*c,sorted_words[c],ordered[c])
print('totals',sum(sorted_words.values()),sum(ordered.values()))
assert ordered=={-1:38880,0:28649291,1:38880}
assert sorted_words=={-1:54,0:43569,1:54}
print('Sorted counts by gcd with 114',sorted(sorted_gcd.items()))
print('Ordered counts by gcd with 114',sorted(by_gcd.items()))
print('All sorted words reconstructed. Maxima by coefficient')
print('coefficient, number of generators, appended pairs, temporary word length')
for c in sorted(ordered):print(c,factors[c],pairs[c],lengths[c])
print('Sorted nonzero-coefficient orbits under units, with sizes')
reps=[]
while exceptional:
    v=min(exceptional)
    orbit={tuple(sorted(u*i%d for i in v)) for u in U}
    assert orbit<=exceptional
    for z in orbit:
        assert all(sum(u*i%d for i in z)==342 for u in U)
    assert len(orbit)==36
    reps.append(v)
    print(v,len(orbit))
    exceptional-=orbit

assert reps==[(1,7,78,79,86,91),(1,13,43,72,103,110),(1,13,43,80,102,103)]

parser=argparse.ArgumentParser()
parser.add_argument('--witness',nargs='+',type=int,help='positive even number of nonzero residues')
args=parser.parse_args()
if args.witness is not None:
    v=tuple(args.witness)
    if (len(v)%2 or not all(0<i<d for i in v)
        or any(sum(u*i%d for i in v)!=57*len(v) for u in U)):
        parser.error('expected a balanced even word')
    c,r=divmod(score(v),9)
    assert r==0
    coeff,delta=reconstruct(v,c)
    print('target',v,'beta coefficient',c)
    for t,n in zip(base,coeff):
        if n:print('concatenate',abs(n),'copies of',tuple(i if n>0 else d-i for i in t))
    for sign in (1,-1):
        for j in range(1,58):
            n=delta[j]//(2 if j==57 else 1)
            if sign*n>0:print('append' if n>0 else 'delete',abs(n),'copies of',(j,d-j))
