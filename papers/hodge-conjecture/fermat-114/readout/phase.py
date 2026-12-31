"""Given q_a(Z) on a diagonal twist, normalize one nonzero K+ trace.
Synthetic controls only. No input geometry is evaluated in this script.
"""
import argparse
from fractions import Fraction as Q
from math import lcm
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from mixed_probe import D,trace,solve
from normalize import phi

def reduce_poly(p):
    f=phi()
    x=list(p)+[0]*max(0,36-len(p))
    for j in reversed(range(36,len(x))):
        a=x[j]
        for k,y in enumerate(f):x[j-36+k]-=a*y
    return x[:36]

def plus_trace(q,j):
    r=[0]*D
    for k,v in enumerate(q):
        r[(k+j)%D]+=v
        r[(-k-j)%D]+=v
    return reduce_poly(r)

def bounded_check(A,b,suite):
    """For this nonsingular integral solve, size the WASM residue list by Hadamard."""
    from math import prod,isqrt
    import sys
    sys.path.insert(0,str(suite))
    from lean_wasm_suite.argon10_triage_and_firewall import ExactQFirewall
    from lean_wasm_suite.wasm_binary_toolchain import PurePythonWasmVM
    cap=2*prod(sum(x*x for x in row)+rhs*rhs for row,rhs in zip(A,b,strict=True))
    def good(p):
        X=[row[:] for row in A]
        for i in range(len(X)):
            j=next((j for j in range(i,len(X)) if X[j][i]%p),None)
            if j is None:
                return False
            X[i],X[j]=X[j],X[i]
            inv=pow(X[i][i],-1,p)
            for j in range(i+1,len(X)):
                c=X[j][i]*inv%p
                X[j]=[(v-c*w)%p for v,w in zip(X[j],X[i])]
        return True
    primes=[]
    modulus=1
    for p in range(1_000_000_007,1_001_000_000,2):
        if any(p%i==0 for i in range(3,isqrt(p)+1,2)) or not good(p):
            continue
        primes.append(p)
        modulus*=p
        if modulus>cap:
            break
    if modulus<=cap:
        raise ArithmeticError("insufficient clean primes in the selected range")
    class SizedFirewall(ExactQFirewall):
        PRIMES=tuple(primes)
    layers=[PurePythonWasmVM((suite/'wasm_artifacts'/f).read_bytes()) for f in
        ('layer1_quotient_triage_v3.wasm','layer2_hypergraph_algebra_vm_v3.wasm')]
    result=SizedFirewall().run_wasm_multiprime_linear_check(*layers,dict(A_q=A,b_q=b,mode='solve'))
    if not result['exact_Q_verified'] or result['rref_rank']!=18:
        raise ArithmeticError("missing exact full-rank certificate")
    w=list(map(Q,result['witness_exact_Q']))
    if len(w)!=18 or any(sum(x*q for x,q in zip(row,w))!=y for row,y in zip(A,b)):
        raise ArithmeticError("WASM residual")
    print('Hadamard bound bits',cap.bit_length(),'modulus bits',modulus.bit_length(),'primes',len(primes))
    return w


def normalize(q,suite=None):
    if len(q)!=36 or any(type(c) not in (int,Q) for c in q):
        raise ValueError('expected 36 exact rational coefficients')
    for j in (0,1):
        t=plus_trace(q,j)
        if any(t):break
    else:raise ValueError('zero input')
    den=lcm(*(x.denominator for x in t))
    t=[int(x*den) for x in t]
    E=[[0]]+[[i,-i] for i in range(1,18)]
    h=[sum(a*trace(k+s) for k,a in enumerate(t)) for s in range(D)]
    A=[[sum(h[(i+k)%D] for i in u for k in v) for u in E] for v in E]
    b=[den*sum(trace(i) for i in u) for u in E]
    _,r=solve(A,b)
    if suite is not None and bounded_check(A,b,suite)!=r:
        raise ArithmeticError('WASM disagrees')
    # Expand each negative coefficient as a positive 57-shift and verify.
    p=[0]*D
    for x,v in zip(r,E):
        for i in v:
            for k,c in enumerate(t):
                p[(k+i+(57 if x<0 else 0))%D]+=abs(x)*c
    if reduce_poly(p)!=[den]+[0]*35:
        raise ArithmeticError('bad projected normalization')
    return j,r

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--suite',type=Path)
    ap.add_argument('--input',type=Path,help='36 whitespace-separated rational coefficients of q in ascending powers of zeta')
    a=ap.parse_args()
    if a.input:
        j,r=normalize(list(map(Q,a.input.read_text().split())),a.suite)
        print('initial rotation',j)
        print('trace-basis correction',*r)
    else:
        for name,q,expected in [('unit',[1],0),('minus',[-1],0),
            ('imaginary',[0,1]+[0]*111+[-1],1),
            ('mixed',[Q(1,3),Q(1,3)],0)]:
            j,r=normalize(reduce_poly(q),a.suite)
            if j!=expected:raise ArithmeticError('bad descent')
            print(name,'rotation',j,'terms',sum(bool(x) for x in r),'passed')
        normalize(reduce_poly([Q(1,3),Q(2,5),Q(-1,7)]),a.suite)
        print('larger fractions passed')
        try:normalize([0]*36,a.suite)
        except ValueError as e:
            if str(e)!='zero input':raise
            print('zero refused')
        else:raise ArithmeticError('zero accepted')
        print('WASM checked' if a.suite else 'independent elimination only')
