"""Finite Fermat-114 rotation decoder. Python 3.10+. Use --suite for SEGFAULT WASM."""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import sys
if not __debug__:raise RuntimeError("run without -O")
D=114
word=(1,25,43,57,102,39,63,68,80,92)
# Control T from the Fermat mixed-probe cyclic convolution.
z=[1]+[0]*113
for a in word:z=[z[i]-z[(i-a)%D] for i in range(D)]
T=[-6*(z[(i-76)%D]-z[(i-38)%D]) for i in range(D)]
def ram(k):return (-1 if k%2 else 1)*(-1 if k%3 else 2)*(-1 if k%19 else 18)
G=[sum((-1)**r*ram(k+sum(u)) for r in range(11) for u in combinations(word,r)) for k in range(D)]
assert all(19*T[j]==2*G[(19-j)%D]-G[-j] for j in range(D))
assert all(T[j+57]==-T[j] for j in range(57))
assert (T[76],T[38])==(-42,42)
W=[[T[(-5*i-j)%D]-T[-j] for j in range(57)] for i in range(D)]
def label(v):
    d=gcd(*v)
    if not d:return ()
    if next(x for x in v if x)<0:d=-d
    return tuple(x//d for x in v)
def score(I):
    return len({label([W[i][j]-W[I[0]][j] for i in I[1:]]) for j in range(57)}-{()})
def fast4(i,j,k):
    observed=set()
    for a,b,c in zip(W[i],W[j],W[k]):
        d=gcd(a,b,c)
        if not d:return False
        if (a or b or c)<0:d=-d
        key=(a//d,b//d,c//d)
        if key in observed:return False
        observed.add(key)
    return True
four=(0,3,5,8)
seven=(0,3,5,8,14,17,19)
def scan():
    best=max(score((0,a,b)) for a,b in combinations(range(1,D),2))
    assert best==score((0,3,41))==43 and score(four)==57
    good={I for I in combinations(range(1,D),3) if fast4(*I)}
    assert len(good)==3620 and four[1:] in good
    # A five-set through zero has four remaining quartet tests, translated.
    count=sum((a,b,d) in good and (a,c,d) in good and (b,c,d) in good
              and (b-a,c-a,d-a) in good for a,b,c in good for d in range(c+1,D))
    assert count==0
    assert all(score(I)==57 for I in combinations(seven,5))
    print("triples max nonzero directions",best,"of 57")
    print("good four-subsets through 0",len(good),"example",four)
    print("five-subsets through 0 with every quartet good",count)
    print("every five of seven pass",seven)
def verifier(path):
    sys.path.insert(0,str(path))
    from lean_wasm_suite.argon10_triage_and_firewall import ExactQFirewall
    from lean_wasm_suite.wasm_binary_toolchain import PurePythonWasmVM
    files=('layer1_quotient_triage_v3.wasm','layer2_hypergraph_algebra_vm_v3.wasm')
    raw=[(path/'wasm_artifacts'/f).read_bytes() for f in files]
    assert [sha256(b).hexdigest() for b in raw]==[
        '5e76f94ff15a5c951afc28aa05dac42df6c3a697d85031d99e85fa4d4ee018ff',
        '759ceacf67306276b71ed802ae7d2e730ff59a0dea145232f6f8de6251020238']
    def verify(r,y,answer):
        A=[[x,1] for x in r]
        layers=[PurePythonWasmVM(b) for b in raw]
        out=ExactQFirewall().run_wasm_multiprime_linear_check(*layers,dict(A_q=A,b_q=y,mode='solve'))
        if not out['exact_Q_verified'] or out['rref_rank']!=2:raise ArithmeticError(out)
        a,b=map(Q,out['witness_exact_Q'])
        if (a,b)!=answer or [a*x+b for x in r]!=y:raise ArithmeticError(out)
    return verify
def decode(I,Y,verify=None):
    if len(Y)!=len(I) or any(type(x) not in (int,Q) for x in Y):raise ValueError('bad input')
    hits=set()
    for omitted in ([None] if I==four else range(7)):
        keep=[i for i in range(len(I)) if i!=omitted]
        y=[Y[i] for i in keep]
        for j in range(57):
            r=[T[(-5*I[i]-j)%D] for i in keep]
            k=next(i for i in range(1,len(r)) if r[i]!=r[0])
            scale=Q(y[k]-y[0],r[k]-r[0])
            offset=y[0]-r[0]*scale
            if scale and [x*scale+offset for x in r]==y:
                sol=(j if scale>0 else j+57,abs(scale),offset)
                if verify and sol not in hits:verify(r,y,(scale,offset))
                hits.add(sol)
    if len(hits)!=1:raise ValueError('no unique single-template fit')
    return hits.pop()
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--suite',type=Path)
    parser.add_argument('--read',nargs='+',type=Q,help='4 clean or 7 possibly corrupted readings')
    args=parser.parse_args()
    check=verifier(args.suite.resolve()) if args.suite else None
    if args.read:
        if len(args.read) not in (4,7):raise ValueError('need four or seven readings')
        print('conditional shift, positive scale, offset',*decode(four if len(args.read)==4 else seven,args.read,check))
    else:
        scan()
        for j in range(D):
            a,b=1+j%5,18*(j%7-3)
            def readings(I):return [a*T[(-5*q-j)%D]+b for q in I]
            assert decode(four,readings(four),check)==(j,a,b)
            for i in range(7):
                y=readings(seven)
                y[i]+=997
                assert decode(seven,y,check if i==j%7 else None)==(j,a,b)
        for I,y in [(four,[3]*4),(seven,[1,2,3,4,5,6,7])]:
            try:decode(I,y)
            except ValueError:pass
            else:raise AssertionError('invalid control accepted')
        print('114 clean fits, 798 one-error fits, two negative controls passed')
        print('SEGFAULT exact WASM verifications',228 if check else 0)
        print('calibration controls only, no geometric inputs')
