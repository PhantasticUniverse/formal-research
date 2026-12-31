"""A complete two-pencil recovery in genus one. Python 3.12 + SymPy."""
import argparse
from fractions import Fraction as Q
from pathlib import Path
import sys
import sympy as s

if not __debug__:
    raise RuntimeError("turn on assertions")
arg=argparse.ArgumentParser()
arg.add_argument('--suite',type=Path)
opt=arg.parse_args()
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'readout'))

# A jet is a polynomial in t=x(X) at P=(0,1), low powers first.
N=18
def shift(a,n):
    return ([Q(0)]*n+a)[:N]
def mul(a,b):
    return [sum(a[j]*b[k-j] for j in range(k+1)) for k in range(N)]
def coeff(a,b,k):
    return sum(a[j]*b[k-j] for j in range(k+1))
one=[Q(1)]+[Q(0)]*(N-1)
t=shift(one,1)
y=one[:]
z=t[:]
w=one[:]
for k in range(1,N):
    y[k]=(int(k==3)-int(k==1)-sum(y[i]*y[k-i] for i in range(1,k)))/Q(2)
    # y*z'=2w from the chosen invariant differential.
    z[k]=(2*w[k-1]-sum(i*z[i]*y[k-i] for i in range(1,k)))/Q(k)
    w[k]=(coeff(mul(z,z),z,k)-z[k]-sum(w[i]*w[k-i] for i in range(1,k)))/Q(2)
assert mul(w,w)==[i+j-k for i,j,k in zip(one,mul(mul(z,z),z),z)]
assert z[:3]==[0,2,Q(-1,2)]
basis=[shift(one,i) for i in range(5)]+[shift(y,i) for i in range(4)]
x,Y=s.symbols("x Y")
# Work modulo Y^2=x^3-x+1, retaining a common polynomial denominator.
def red(f):
    num,den=s.fraction(s.together(f))
    def rem(a):
        terms=s.Poly(s.expand(a),x,Y,domain=s.QQ).terms()
        return s.expand(sum(c*x**i*Y**(j%2)*(x**3-x+1)**(j//2) for (i,j),c in terms))
    a,b=rem(num),rem(den)
    assert b!=0
    return a/b
def zero(f): return red(f)==0
def poly(a):
    return sum(a[i]*x**i for i in range(5))+Y*sum(a[5+i]*x**i for i in range(4))
def pencil(label,vals):
    A=s.Matrix([mul(f,u) for u in vals for f in basis]).T
    sols=A.nullspace()
    assert len(sols)==1
    v=sols[0]
    assert A*v==s.zeros(18,1)
    p=next(i for i,c in enumerate(v) if c)
    v=v/v[p]
    if opt.suite:
        from mixed_probe import wasm
        # Replace one dependent jet row by a normalization.
        ids=A.T.rref()[1]
        T=[[Q(a) for a in A.row(i)] for i in ids]+[[int(i==p) for i in range(18)]]
        rhs=[0]*17+[1]
        assert wasm(T,rhs,opt.suite)==list(map(Q,v))
    print(label,'rank',A.rank(),'kernel',*v)
    return red(-poly(v[:9])/poly(v[9:]))
# The two target ratios are x(Y-P) and 1/x(Y).
u=pencil('2P',[mul(z,z),[2*i-j+2*k for i,j,k in zip(one,z,w)]])
r=pencil('P+Q',[z,one])
Z=1/r
W=red((Z**2*u+Z-2)/2)
assert zero(W**2-Z**3+Z-1)
# Independently verify the defining equations in the function field by
# intersecting the tangent at X with the cubic, then the line through -P.
a=(3*x**2-1)/(2*Y)
x2=red(a**2-2*x)
y2=red(a*(x-x2)-Y)
b=red((y2+1)/x2)
assert zero(Z-(b*b-x2))
assert zero(W-(1-b*Z))
print('recovered x and y match the prescribed graph in the function field')
if opt.suite:
    print('SEGFAULT exact WASM checks on both normalized systems matched')
