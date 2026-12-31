"""Integral decomposition with literal letter bookkeeping for any balanced word."""
from collections import Counter
from math import gcd, lcm
import sympy as sp
from sys import argv

if not __debug__:
    raise RuntimeError("assertions required")
d=114
units=[u for u in range(1,d) if gcd(u,d)==1]
half=units[:18]
assert set(half+[d-u for u in half])==set(units)
blocks=[(i,i+57,114-2*i,57) for i in range(1,29)]
blocks+=[(i,i+38,i+76,114-3*i) for i in range(1,10)]
blocks.append((1,25,39,43,57,63,68,80,92,102))
def fold(word):
    c=Counter(word)
    return sp.Matrix([c[i]-c[d-i] for i in range(1,57)])
S=sp.Matrix([[2*((j*u)%d)-d for j in range(1,57)] for u in half])
R=sp.Matrix.hstack(*map(fold,blocks))
J=[*range(1,37),38,39]  # zero-based indices
P=sp.eye(56)[J,:]
M=P*R
assert M.det()==-1 and S*R==sp.zeros(18,38)
T=M.inv()*P
assert all(x.is_Integer for x in T) and T*R==sp.eye(38)
# A fixed identity for arbitrary length. Clear all denominators and recheck.
complement=sp.eye(56)[:,[j for j in range(56) if j not in J]]
B=complement*(S*complement).inv()
c=lcm(*(int(a.q) for a in B))
A=c*B
assert all(x.is_Integer for x in A)
assert c*sp.eye(56)==c*R*T+A*S
ell=[len(w) for w in blocks]
bound=max(sum(abs(T[i,j])*ell[i] for i in range(38)) for j in range(56))
print('identity checked, denominator',c,'letter cost bound',bound)
print('maximum padded length / input length at most',bound+2)

def opposite(a):
    return tuple(d-t for t in a)
def pairs(v):
    assert all(v[j]==v[d-j] for j in range(1,57)) and v[57]%2==0
    return [(j,d-j) for j in range(1,58) for _ in range(v[j]//(1+(j==57)))]

def recipe(target,verbose=True):
    if not target or len(target)%2 or any(not 1<=i<d for i in target):
        raise ValueError('positive even length with entries in 1..113 required')
    x=fold(target)
    if any(S*x):
        raise ValueError('unbalanced word')
    coeff=T*x
    assert R*coeff==x
    parts=[w if h>0 else opposite(w) for w,h in zip(blocks,coeff) for _ in range(abs(h))]
    v=Counter(t for w in parts for t in w)
    w=Counter(target)
    # Pad until every required letter is present.
    for j in range(1,58):
        deficit=max(0,w[j]-v[j])
        if j==57:
            assert deficit%2==0
            deficit//=2
        if deficit:
            parts.extend([(j,d-j)]*deficit)
            v[j]+=deficit
            v[d-j]+=deficit
    assert w<=v
    remove=pairs(v-w)
    assert sum(map(len,parts))<=(bound+2)*len(target)
    assert Counter(i for block in parts for i in block)==w+Counter(i for z in remove for i in z)
    if verbose:
        print('target',*target)
        print('join',dict(Counter(parts)))
        print('delete',dict(Counter(remove)),'then permute')
    return int(coeff[-1])
if len(argv)>1:
    recipe(tuple(map(int,argv[1:])))
else:
    for word in blocks:
        assert recipe(word,False)==int(len(word)==10)
        assert recipe(opposite(word),False)==-int(len(word)==10)
    assert recipe((57,57,3,111))==0
    assert recipe((1,7,78,79,86,91))==1
    assert recipe(blocks[-1]*2+opposite(blocks[0])+(57,57),False)==2
    try:
        recipe((1,2,3,4),False)
    except ValueError as e:
        assert str(e)=='unbalanced word'
    else:
        raise ArithmeticError("negative control accepted")
    print("all generator, conjugate, repeated, 57 and rejection controls passed")
