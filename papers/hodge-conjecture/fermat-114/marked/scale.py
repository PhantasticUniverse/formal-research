"""Exact conormal lifts for the second line pencil. Python 3.12, SymPy 1.12."""
from math import gcd
from pathlib import Path
from csv import DictReader
from sys import argv
from sympy.polys.fields import field
from sympy.polys.domains import QQ

if not __debug__:
    raise RuntimeError("assertions required")
root = Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parents[1]
a=(1,25,43,57,102)
b=(39,63,68,80,92)
m=((0,0,1,2),(0,0,3,0),(1,2,0,0),(2,0,0,1),(0,1,0,2))
d=114
K,v=field('v',QQ)
P=v**3+9*v**2+6*v+1
D=-(2*v+1)*(v*v-2*v-1)
x=-v*D**8/P**9
z=-P/D
R=[-x*z**6*(3*v+1),-x*z**3]
T=[z**4*v,z]
S=[K.zero,K.one]
U=[K.one]

def product(*args):
    out=[K.one]
    for f in args:
        c=[K.zero]*(len(f)+len(out)-1)
        for i,y in enumerate(out):
            for l,t in enumerate(f):
                c[i+l]+=y*t
        out=c
    return out

G=[2*R[0]/x,2*R[1]/x,K.one]
H=[3*x*y for y in product(T,T)]
H[0]+=1
assert H[0]
cols=[G+[K.zero],[K.zero]+G,H+[K.zero],[K.zero]+H]
# Linear functional recovering the constant R variation.
mat=[c+[K.one if i==0 else K.zero] for i,c in enumerate(cols)]
for i in range(4):
    j=next(j for j in range(i,4) if mat[j][i])
    mat[i],mat[j]=mat[j],mat[i]
    mat[i]=[x0/mat[i][i] for x0 in mat[i]]
    for j in range(4):
        if j!=i:
            mat[j]=[x0-mat[j][i]*y for x0,y in zip(mat[j],mat[i])]
res=[r[-1]/H[0] for r in mat]
assert [sum(x0*y for x0,y in zip(res,c)) for c in cols]==[1/H[0],0,0,0]
with (root/'pencil/forms.csv').open() as f:
    generators={int(r['j']):list(map(int,r['polynomial_in_ascending_order'].split())) for r in DictReader(f)}
data={}
for k in range(d):
    if gcd(k,d)!=1 or sum(k*i%d for i in a)!=2*d:
        continue
    j=-17*k%d
    C=[(-k*i)%d for i in b]
    assert sum(C)==2*d
    power=[sum(e*f for e,f in zip(C,col)) for col in zip(*m)]
    assert all(t%d==0 and t>=d for t in power)
    power=[t//d-1 for t in power]
    assert sum(power)==2
    M=product(*[p for p,r in zip((R,S,T,U),power) for _ in range(r)])
    delta=sum(c*t for c,t in zip(res,[K.zero]+M))
    assert (C[1]-C[3]+j)%d==0
    coeff=x**((C[1]-C[3]+j)//d)*x.diff(v)/(d*x)*delta
    gen=D**(8*j//d)*P**(-9*j//d)*sum(c*v**l for l,c in enumerate(generators[j]))
    ratio=coeff/gen
    assert ratio and ratio.numer.degree()==ratio.denom.degree()==0
    data[k]=(j,str(ratio))
    print(k,j,''.join(map(str,power)),ratio,flush=True)
assert len(data)==18
