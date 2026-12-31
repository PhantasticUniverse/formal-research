"""Exact Pham sheet readout. Geometric intersections must be supplied."""
from itertools import product
from math import gcd, prod
from pathlib import Path
import argparse
import sys
import sympy as sp

if not __debug__:
    raise RuntimeError('enable assertions')
parser=argparse.ArgumentParser()
parser.add_argument('--counts',type=int,nargs=114,metavar='M')
parser.add_argument('--suite',type=Path)
opt=parser.parse_args()
d=114
U=[u for u in range(d) if gcd(u,d)==1]
words=((1,7,78,79,86,91),(1,13,43,72,103,110),(1,13,43,80,102,103))
T=sp.Symbol('T')
phi=sp.Poly(sp.cyclotomic_poly(d,T),T,domain=sp.ZZ)
assert phi.degree()==36 and phi.eval(1)==1
strides=(57,38,6)
c=[0]*d
for bits in product((0,1),repeat=3):
    c[sum(i*j for i,j in zip(strides,bits))]+=(-1)**sum(bits)
assert sum(map(abs,c))==8
print('filter',[(i,x) for i,x in enumerate(c) if x])
for p in (2,3,19):
    assert all(sum(c[j::d//p])==0 for j in range(d//p))
assert all((u in U)==all(u*s%d for s in strides) for u in range(d))

def tr(k):
    return prod(p-1 if k%p==0 else -1 for p in (2,3,19))

a=[c[j]-c[j-1] for j in range(d)]
assert all(sum(a[k]*tr(k-j) for k in range(d))==d*a[j] for j in range(d))
A=sp.Matrix(36,36,lambda i,j:a[(i-j)%d])
assert A.det()==1 and all(x.is_Integer for x in A.inv())
print('delta vs B',a[0],'first 36 by 36 determinant',A.det())

def readings(m):
    return [sum(c[(j-t)%d]*m[j] for j in range(d)) for t in range(36)]

def poly(m):
    return sp.Poly.from_list(list(reversed(m)),T,domain=sp.ZZ).rem(phi)

def delta(s):
    # Formal primitive-frequency data, not transverse geometric counts.
    return [int(i==s%d)-int(i==(s-1)%d) for i in range(d)]

for s in range(d):
    assert readings(delta(s))==[a[(s-j)%d] for j in range(36)]
base=poly(delta(0))
ibase=sp.Poly(sp.invert(base,phi).as_expr(),T,domain=sp.ZZ)
assert (base*ibase).rem(phi)==poly([1])
neg_gamma=poly([int(i==76)-int(i==38) for i in range(d)])
assert (neg_gamma**2).rem(phi)==poly([-3])

def x(m):
    return (poly(m)*ibase).rem(phi)

def coeffs(p):
    return [int(p.nth(i)) for i in range(36)]

C=sp.Matrix(36,d,lambda i,j:c[(j-i)%d])
X=sp.Matrix.hstack(*(sp.Matrix(coeffs(x([0]*i+[1]+[0]*(d-i-1)))) for i in range(d)))
assert X==A.T.inv()*C
print('all 114 basis inputs, sheet formula equals inverse matrix')
target=[v-w for v,w in zip(delta(76),delta(38))]
assert x(target)==neg_gamma
assert readings(target)==list(A.T*sp.Matrix(coeffs(neg_gamma)))
assert x([1]*d).is_zero
for word in words:
    assert all(sum((u*k)%d for k in word)==3*d for u in U)
    for h in word[1:]:
        assert all(sum(c[(j+h*r)%d] for r in range(d))==0 for j in range(d))
    assert all((word[i]+word[j])%d for i in range(6) for j in range(i))
    for u in U:
        z=pow(5,u,229)
        assert pow(z,114,229)==1 and all(pow(z,s,229)!=1 for s in strides)
        w=prod(1-pow(z,h,229) for h in word)%229
        D=prod(1-pow(z,h,229) for h in word[1:])%229
        assert w*pow(D,-1,229)%229==(1-z)%229
        assert sum(m*pow(z,j,229) for j,m in enumerate(target))%229==(
            (pow(z,76,229)-pow(z,38,229))*(1-pow(z,-1,229)))%229
print('3 words, 108 reductions at 229, face sums and paired-plane exclusions checked')
print('target 36 readings',*readings(target))
if opt.suite:
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'readout'))
    from mixed_probe import wasm
    m=[v+(j%6)**2+int(j%57==11) for j,v in enumerate(target)]
    assert x(m)==neg_gamma
    answer=wasm([[int(k) for k in r] for r in A.T.tolist()],readings(m),opt.suite)
    assert coeffs(neg_gamma)==answer
    print('SEGFAULT WASM matched all 36 target coordinates in the noisy control')
if opt.counts:
    m=opt.counts
    print('B pairing',readings(m)[0])
    print('rotations',*readings(m))
    print('x in ascending powers of zeta',*coeffs(x(m)))
    print('3 times normalized period in ascending powers',*coeffs((-x(m)*neg_gamma).rem(phi)))
    print('nonzero packet',not x(m).is_zero,'normalized period one',x(m)==neg_gamma)
# Gram matrix on the B rotations, from the marked Pham form.
for b in words:
    g=prod(1-T**k for k in b)
    h=(1-T)*(1-T**113)*sum(x*T**i for i,x in enumerate(c))*sum(x*T**((-i)%114) for i,x in enumerate(c))
    phiq=phi.set_domain(sp.QQ)
    q=sp.Poly(h,T,domain=sp.QQ)*sp.invert(sp.Poly(g,T,domain=sp.QQ),phiq)
    q=q.rem(phiq).mul_ground(d**3)
    e=[sum(q.nth(i)*tr(j+i) for i in range(36)) for j in range(d)]
    assert all(k.is_Integer for k in e)
    G=sp.Matrix(36,36,lambda i,j:e[(i-j)%d])
    assert G==G.T
    print('Gram',b,G[0,0],gcd(*map(int,e)),dict(sorted(sp.factorint(G.det(method="domain-ge")).items())))
