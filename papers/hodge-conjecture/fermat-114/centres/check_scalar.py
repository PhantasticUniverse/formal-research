"""Exact trace matrix for one first cylinder. No measured intersection input."""
from fractions import Fraction
from math import gcd
if not __debug__: raise RuntimeError("Assertions required")
d=114
U=[j for j in range(d) if gcd(j,d)==1]
def tr(j):
    return (-1 if j%2 else 1)*(2 if j%3==0 else -1)*(18 if j%19==0 else -1)
def matrix(j):
    return [tr(j)]+[tr(j-k)+tr(j+k) for k in range(1,18)]
def solve(M,b):
    m=[[Fraction(v) for v in row+[t]] for row,t in zip(M,b,strict=True)]
    det=Fraction(1)
    for i in range(18):
        k=next(k for k in range(i,18) if m[k][i])
        if k!=i:
            m[k],m[i]=m[i],m[k]
            det=-det
        piv=m[i][i]
        det*=piv
        m[i]=[v/piv for v in m[i]]
        for k in range(18):
            if i!=k:
                m[k]=[x-m[k][i]*y for x,y in zip(m[k],m[i],strict=True)]
    return det,[row[-1] for row in m]
def read(B):
    assert len(B)==18 and all(type(x) is int and x%3==0 for x in B) and B[0]%6==0
    return solve([matrix(j) for j in range(18)],[x//3 for x in B])
# Independent trace check via evaluation of all conjugates modulo 229.
p=229
root=next(t for t in range(1,p) if pow(t,114,p)==1 and all(pow(t,j,p)!=1 for j in (6,38,57)))
assert all(tr(j)%p==sum(pow(root,j*k,p) for k in U)%p for j in range(114))
for j in range(114):
    assert (2*tr(j)-tr(j+38)-tr(j+76))==3*tr(j)
print('Independent root check modulo 229, all 114 traces and projector multipliers')
# Synthetic calibrations. Positive constant dominates all other terms.
for v in [[114**3]+[0]*17,[1000]+list(range(1,18))]:
    B=[3*sum(x*y for x,y in zip(matrix(j),v,strict=True)) for j in range(114)]
    det,coords=read(B[:18])
    assert coords==v
    assert all(B[k]==B[-k] and B[(k+57)%114]==-B[k] for k in range(114))
    print('Synthetic B[0:3]',B[:3],'recovered coordinates',list(map(int,coords)))
print('Trace matrix determinant',det)
