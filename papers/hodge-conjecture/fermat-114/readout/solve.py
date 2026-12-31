"""Explicit Abel starting fibres and 334 by 18 differential image check."""
import csv,sys
from fractions import Fraction as Q
from pathlib import Path
from math import gcd
import argparse
if not __debug__:
    raise RuntimeError("turn on assertions")
arg=argparse.ArgumentParser()
arg.add_argument('--suite', type=Path)
arg.add_argument('--root', type=Path,default=Path(__file__).resolve().parents[1])
opt=arg.parse_args()
sys.path.insert(0,str(opt.root/'readout'))
from mixed_probe import A,wasm,dot
with (opt.root/'pencil/forms.csv').open() as f:
    rows={int(r['j']):r for r in csv.DictReader(f)}
R={j:int(r['dimension']) for j,r in rows.items()}
blocks=[sum(k>=i for k in R.values()) for i in range(1,6)]
assert blocks==[113,96,55,55,15] and sum(blocks)==334
print('Starting fibres',blocks)
J=[j for j,r in rows.items() if int(r['rank'])==1 and gcd(j,114)==1]
K=[k for k in range(114) if gcd(k,114)==1 and sum(i*k%114 for i in A)==228]
assert len(J)==18 and sorted((-17*k)%114 for k in K)==J
print('unit pairs',[(k,(-17*k)%114) for k in K])
def P(v):return v**3+9*v*v+6*v+1
def D(v):return -(2*v+1)*(v*v-2*v-1)
assert all(i*D(i)*P(i) for i in range(1,6))
# Pullback from H^0(C2,Omega). Hold the 18 unknown first-curve
# one-forms in the columns of the transpose.
M=[]
for j,r in rows.items():
    c=R[j]
    if j not in J:
        M.extend([[0]*18 for _ in range(c)])
        continue
    w=list(map(Q,r['polynomial_in_ascending_order'].split()))
    T=list(map(Q,r['projector_by_rows'].split()))
    assert len(w)==c and len(T)==c*c
    pivot=next(i for i,x in enumerate(w) if x)
    a=[x/w[pivot] for x in T[c*pivot:c*pivot+c]]
    assert dot(a,w)==1 and all(w[i]*a[k]==T[i*c+k] for i in range(c) for k in range(c))
    M.extend([[x if l==j else 0 for l in J] for x in a])
print('image matrix',len(M),'by',len(J),'nonzero rows',sum(any(row) for row in M))
assert len(M)==334
for t in ([Q((-1)**i*(i+1),i+2) for i in range(18)],[Q(int(j==97)) for j in J]):
    y=[dot(row,t) for row in M]
    want=[next(b/row[i] for row,b in zip(M,y) if row[i]) for i in range(18)]
    assert want==t
    if opt.suite:
        assert wasm(M,y,opt.suite)==want
    print('control recovered',sum(bool(x) for x in want),'directions', 'WASM and exact' if opt.suite else 'exact')
