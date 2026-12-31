"""Conditional mixed-divisor readout and finite tests for Fermat 114.
Python 3.10+. Optional SEGFAULT v3.1.0 suite. No network or external packages.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

D=114
A=(1,25,43,57,102)
B=(39,63,68,80,92)
units=tuple(k for k in range(D) if gcd(k,D)==1)
def support(a):
    return tuple(k for k in range(D) if all(k*i%D for i in a))
def possible():
    ka,kb=support(A),support(B)
    def ages(a,labels):
        return {k:tuple(sum((u*k*j)%D for j in a) for u in units) for k in labels}
    a,b=ages(A,ka),ages(B,kb)
    return {(k,l) for k in ka for l in kb if all(
        x+y==5*D for x,y in zip(a[k],b[l]))}
def trace(k):
    return (1 if k%2==0 else -1)*(2 if k%3==0 else -1)*(18 if k%19==0 else -1)
def gram():
    words=A+B
    w=[((-1)**r,sum(s)) for r in range(11) for s in combinations(words,r)]
    return tuple(sum(c*trace(i+k) for c,i in w) for k in range(D))
G=gram()
def h(k):
    return G[k%D]-2*G[(k+19)%D]
M=tuple(tuple(h(j)-h(j+5*q) for j in range(36)) for q in range(1,37))
def dot(v,w):return sum(i*j for i,j in zip(v,w,strict=True))
def solve(A,b):
    """Independent fraction-free elimination then exact back substitution."""
    n=len(A)
    X=[list(r)+[v] for r,v in zip(A,b,strict=True)]
    prev=sgn=1
    for k in range(n):
        idx=next((i for i in range(k,n) if X[i][k]),None)
        if idx is None:raise ValueError("singular matrix")
        if idx!=k:
            X[k],X[idx]=X[idx],X[k]
            sgn=-sgn
        p=X[k][k]
        for i in range(k+1,n):
            # All but the RHS remain integers.
            for j in range(k+1,n):
                X[i][j],r=divmod(p*X[i][j]-X[i][k]*X[k][j],prev)
                if r:raise ArithmeticError("inexact division")
            X[i][-1]=Q(p*X[i][-1]-X[i][k]*X[k][-1],prev)
        prev=p
    result=[Q(0)]*n
    for i in reversed(range(n)):
        result[i]=Q(X[i][-1]-dot(X[i][i+1:n],result[i+1:]),X[i][i])
    if [dot(r,result) for r in A]!=list(b):raise ArithmeticError("residual")
    return sgn*prev,result
def wasm(A,b,suite):
    """SEGFAULT's multi-prime WASM reconstructs the coefficient vector."""
    sys.path.insert(0,str(suite))
    from lean_wasm_suite.argon10_triage_and_firewall import ExactQFirewall
    from lean_wasm_suite.wasm_binary_toolchain import PurePythonWasmVM
    layers=[PurePythonWasmVM((suite/'wasm_artifacts'/f).read_bytes()) for f in
        ('layer1_quotient_triage_v3.wasm','layer2_hypergraph_algebra_vm_v3.wasm')]
    got=ExactQFirewall().run_wasm_multiprime_linear_check(*layers,dict(A_q=A,b_q=b,mode='solve'))
    if not got['exact_Q_verified']:raise ValueError("no WASM certificate",got)
    w=list(map(Q,got['witness_exact_Q']))
    if [dot(row,w) for row in A]!=list(b):raise ValueError("bad WASM residual")
    return w
def recover(y,suite=None):
    if len(y)!=37 or any(type(v) not in (Q,int) for v in y):
        raise ValueError("supply 37 exact intersections")
    b=[v-y[0] for v in y[1:]]
    det,result=solve(M,b)
    if suite is not None and wasm(M,b,suite)!=result:
        raise ValueError("WASM result differs from independent elimination")
    nuisance=y[0]+dot(result,[h(i) for i in range(36)])
    return det,result,nuisance

def coeff(word):
    v=[1]+[0]*(D-1)
    for k in word:v=[v[i]-v[(i-k)%D] for i in range(D)]
    return v

def table():
    # Distinct calculation by explicit cyclic convolution, no trace inputs.
    x,y=coeff(A),coeff(B)
    z=[sum(x[i]*y[(s-i)%D] for i in range(D)) for s in range(D)]
    return [-6*(z[(s-76)%D]-z[(s-38)%D]) for s in range(D)]

def echo(s):
    # Trace of zeta_38^s in the extra rational orbit.
    return (-1 if s%2 else 1)*(18 if s%19==0 else -1)

def test(suite=None,peer=None):
    if not __debug__:raise RuntimeError("keep assertions on")
    expected={(u,u) for u in units}
    extra={(3*u%D,18*u%D) for u in units}
    pairs=possible()
    assert expected.isdisjoint(extra) and pairs==expected|extra
    assert len(expected)==36 and len(extra)==18
    assert all((6*k-l)%D==0 for k,l in extra)
    assert all((38*k)%D==0 for k,l in extra)
    assert all((-5*u)%D in units for u in units)
    # Check the compressed expression against the geometric sum on every surviving mode.
    for k,l in pairs:
        for shift in (76,38):
            left=[0]*D
            for j in range(D):left[((j+shift)*k-j*l)%D]+=1
            if shift==76:f=left
            else:f=[a-b for a,b in zip(f,left)]
        right=[0]*D
        right[76*k%D]+=D
        right[38*k%D]-=D
        # On extra modes, shifting j by 0 preserves k and the two sums cancel entrywise.
        assert f==right
    print('pairs scanned',len(support(A))*len(support(B)),'allowed',len(pairs),
          'coupled',len(expected),'extra',len(extra))
    assert sum(i for i in A)==2*D and sum(i for i in B)==3*D
    assert tuple(-17*k%D for k in (-9,3,-4,2,8))==B and -97%D==17
    T=table()
    assert all(-h(-s)==19*T[s] for s in range(D))
    for i in range(D):
        assert D*(T[(i+76)%D]-T[(i+38)%D])==-18*G[i]
    if peer:
        import csv
        thetable=(peer/'logs/check_integral.log').read_text().splitlines()[4]
        assert T==list(map(int,thetable.split()))
        with (peer/'join/period/gram.csv').open() as f:
            assert [[int(x) for x in line] for line in csv.reader(f)]==[
                [G[(i-j)%D] for j in range(36)] for i in range(36)]
        line=next(row for row in (peer/'pencil/forms.csv').read_text().splitlines() if row.startswith('97,'))
        assert line.split(',')[2:4]==['1','1 0 -3 4']
        print('peer comparison: 114 entries, 1296 Gram slots, j=97 generator matched')
    print('D0 per m: row 76',T[76],'row 38',T[38],'square',D*(T[76]-T[38]))
    cases=[([1]+[0]*35,0),([0]*36,1),
           ([(-1)**j*(j+1) for j in range(36)],7)]
    for case,(weights,noise) in enumerate(cases):
        def C(p,q):
            return sum(a*T[(p+q-j)%D] for j,a in enumerate(weights))+noise*echo(p+6*q)
        y=[C(-6*q,q) for q in range(37)]
        det,out,nu=recover(y,suite)
        assert out==[Q(a,19) for a in weights] and nu==18*noise
        for r in range(D):
            full=sum(C(j+r+76,-j)-C(j+r+38,-j) for j in range(D))
            assert full==D*(C(r+76,0)-C(r+38,0))
            assert full==-18*sum(a*G[(r-i)%D] for i,a in enumerate(weights))
        print('case',case,'coefficients recovered',len(out),'nonzero',sum(bool(a) for a in out),
              'constant',nu,'114 pairings matched')
    print('readout determinant',det)
    print('solver', 'SEGFAULT v3.1.0 WASM plus exact elimination' if suite else 'exact elimination only')
    print('No independent geometric measurement supplied.')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--suite',type=Path,help='extracted SEGFAULT v3.1.0 directory')
    ap.add_argument('--peer',type=Path,help='formal-research papers/hodge-conjecture/fermat-114 directory')
    ap.add_argument('--read',type=Path,help='37 whitespace-separated integer or rational raw intersections c(-6q,q)')
    opt=ap.parse_args()
    if opt.read:
        import re
        raw=opt.read.read_text().split()
        if len(raw)!=37 or any(not re.fullmatch(r'-?[0-9]+(?:/[1-9][0-9]*)?',x) for x in raw):
            raise ValueError('37 integers or integer fractions required')
        det,out,nu=recover(list(map(Q,raw)),opt.suite)
        print('conditional readout only, input geometry unchecked')
        print('constant',nu,'determinant',det)
        print('coefficients after sorted join on t_j-2t_(j+19):',*(x*D**9 for x in out))
    else:test(opt.suite,opt.peer)
