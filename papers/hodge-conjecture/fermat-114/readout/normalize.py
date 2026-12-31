"""Normalize a measured nonzero readout by a rational polynomial of degree <36."""
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import argparse,re
import sys
from pathlib import Path as SourcePath
sys.path.insert(0, str(SourcePath(__file__).resolve().parent))
from mixed_probe import recover,solve,G,D,table,echo

def phi():
    # Phi_114(X) = Phi_19(-X^3)/Phi_19(-X), since 114=2*3*19.
    f=[0]*55
    for j in range(19):f[3*j]=(-1)**j
    out=[0]*37
    for j in reversed(range(37)):
        out[j]=f[j+18]
        for k in range(19):f[j+k]-=out[j]*(-1)**k
    if any(f) or out[-1]!=1:raise ArithmeticError("bad cyclotomic polynomial")
    return out

def normalizer(lam):
    if len(lam)!=36 or not any(lam):raise ValueError("nonzero coupled input required")
    a=[v*D**9 for v in lam]
    den=lcm(*(v.denominator for v in a))
    x=[int(den*v) for v in a]
    # Trace pairing against w*Z^k, k=0,...,35.
    t=[sum(G[(k+j)%D]*c for j,c in enumerate(x)) for k in range(71)]
    _,r=solve([t[i:i+36] for i in range(36)],[den*g for g in G[:36]])
    # Independently check the inverse by polynomial remainder.
    f=phi()
    p=[Q(0)]*71
    for i,h in enumerate(a):
        for j,c in enumerate(r):p[i+j]+=h*c
    for i in reversed(range(35)):
        v=p[36+i]
        for k,y in enumerate(f):p[i+k]-=v*y
    if p!=[1]+[0]*70:raise ArithmeticError('wrong inverse')
    return r

def check():
    if not __debug__:raise RuntimeError("keep assertions enabled")
    T=table()
    for label,coeff in [('unit',[1]+[0]*35),('all',[(j+1)*(-1)**j for j in range(36)])]:
        def c(p,q):
            return sum(m*T[(p+q-j)%D] for j,m in enumerate(coeff))+7*echo(p+6*q)
        y=[c(-6*q,q) for q in range(37)]
        det,x,nu=recover(y)
        r=normalizer(x)
        if label=='unit':
            assert r==[Q(1,6*D**8)]+[0]*35
        assert all(c(-6*(q+57),q+57)==2*nu-y[q] for q in range(37))
        print(label,'verified normalization modulo Phi_114, nonzero coefficients',
              sum(bool(v) for v in r),', 37 held-out rows matched')
    try:normalizer([Q(0)]*36)
    except ValueError: print('zero coupled input refused')
    else:raise AssertionError("zero unexpectedly inverted")

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--read',type=Path,help='same 37 exact pairings as mixed_probe.py')
    ap.add_argument('--held',type=Path,help='optional 37 additional rows at q=57,...,93')
    opt=ap.parse_args()
    def rows(path):
        vals=path.read_text().split()
        if len(vals)!=37 or any(not re.fullmatch(r'-?[0-9]+(?:/[1-9][0-9]*)?',x) for x in vals):
            raise ValueError('37 exact integers or fractions required')
        return list(map(Q,vals))
    if opt.read:
        y=rows(opt.read)
        _,x,nu=recover(y)
        if opt.held and rows(opt.held)!=[2*nu-v for v in y]:
            raise ValueError("failed held-out pairing comparison")
        print('conditional rotation polynomial coefficients, low to high')
        print(*(str(c) for c in normalizer(x)))
    elif opt.held:ap.error('--held requires --read')
    else:check()
