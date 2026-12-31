"""Integral reverse join for the third exceptional packet of F114. Python 3.10+."""
import argparse
from fractions import Fraction as Q
from math import gcd,prod
from pathlib import Path
import sys
if not __debug__:raise RuntimeError('keep assertions enabled')
p=argparse.ArgumentParser()
p.add_argument('--suite',type=Path)
p.add_argument('--root',type=Path,help='optional Fermat-114 tree to regenerate the auxiliary Jacobians')
opt=p.parse_args()
d=114
A=(1,25,43,57,102)
B=(39,63,68,80,92)
beta=tuple(sorted(A+B))
target=(1,13,43,80,102,103)
left3=(25,63,101,39)
left2=(11,68,92,57)
pairs=(11,103,13,101)
shuffle=(0,12,3,7,9,11,1,5,13,2,10,6,8,4)
def inversions(t):return sum(i>j for k,i in enumerate(t) for j in t[k+1:])
assert inversions(A+B)==7 and inversions(shuffle)==43
assert tuple((beta+pairs)[i] for i in shuffle)==target+left3+left2
U=[u for u in range(1,d) if gcd(u,d)==1]
def age(word,u):return sum(i*u%d for i in word)
def support(word):return [k for k in range(d) if all(k*x%d for x in word)]
def sig(word,k):return tuple(age(word,k*u) for u in U)
ka,kb=support(A),support(B)
aa={k:sig(A,k) for k in ka}
bb={k:sig(B,k) for k in kb}
allowed={(k,l) for k in ka for l in kb if all(a+b==5*d for a,b in zip(aa[k],bb[l]))}
assert allowed=={(u,u) for u in U}|{(3*u%d,18*u%d) for u in U}
for u in U:
    assert [(k,l) for k,l in sorted(allowed) if k==u]==[(u,u)]
    assert all(age(w,u)*2==len(w)*d for w in (beta,target,left2,left3,pairs))
    assert tuple(((beta+pairs)[i]*u)%d for i in shuffle)==tuple(z*u%d for z in target+left3+left2)
print('Input pairs',len(allowed),'unit diagonal',len(U),'surviving final test. Inversions 7 and 43.')
# Simple power basis using Phi_114*(1-X+X^2)=1-X^19+X^38.
aux=[0]*39;aux[0]=aux[-1]=1;aux[19]=-1
phi=[0]*37
for i in reversed(range(37)):
    phi[i]=aux[i+2]
    for j,x in enumerate((1,-1,1)):aux[i+j]-=phi[i]*x
assert not any(aux)
one=(1,)+(0,)*35
def scale(c,a):return tuple(c*x for x in a)
def add(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
def sub(a,b):return add(a,scale(-1,b))
powers=[one]
for i in range(d):
    a=powers[-1]
    powers.append(sub((0,)+a[:-1],scale(a[-1],phi[:-1])))
assert powers[-1]==one and len(set(powers))==114
def z(i):return powers[i%d]
def mul(*args):
    v=one
    for f in args:
        h=[0]*71
        for i,x in enumerate(v):
            if x:
                for j,y in enumerate(f):
                    if y:h[i+j]+=x*y
        for i in reversed(range(35)):
            x=h[i+36]
            if x:
                for j,y in enumerate(phi):h[i+j]-=x*y
        assert not any(h[36:])
        v=tuple(h[:36])
    return v
def sigma(f,u):
    v=scale(0,one)
    for i,x in enumerate(f):
        if x:v=add(v,scale(x,z(i*u)))
    return v
def bar(f):return sigma(f,-1)
def m(k):return sub(one,z(k))
def weight(v):return mul(*(m(i) for i in v))
def trace(v):
    return sum(x*prod(q-1 if i%q==0 else -1 for q in (2,3,19)) for i,x in enumerate(v))
gamma=sub(z(38),z(76))
F=weight([57,38,6,1])
W=weight(beta)
E=(25,39,43,63,68,80,92)
r=mul(z(-26),add(one,z(-6)),weight([-j for j in E]))
s=scale(-1,mul(gamma,z(-26),add(one,z(-6)),m(-13),m(11),weight([-j for j in (25,43,63,68,80)])))
assert mul(gamma,gamma)==scale(-3,one)
assert mul(bar(r),F)==scale(-1,mul(gamma,W))
h_num=mul(gamma,m(-13))
h_den=mul(add(one,z(11)),sub(z(75),one))
assert mul(s,h_den)==mul(r,h_num)
# Unfactored scalar of the two forward point joins, odd permutation and
# two raw transposed joins. Numerator and denominator refer to one unit label.
num=scale(-d**2*57*38*2*3,mul(sub(z(-11),z(11)),sub(z(75),one)))
den=scale(d**4,mul(m(-11),m(-13),gamma))
assert mul(num,h_num)==mul(den,h_den)
assert mul(s,num)==mul(r,den)
assert mul(bar(s),bar(num),F)==scale(-1,mul(gamma,W,bar(den)))
for u in U:
    assert sigma(mul(s,num),u)==mul(sigma(r,u),sigma(den,u))
print('Integral rotation coefficients s, ascending powers:',*s)
print('Nonzero terms',sum(bool(i) for i in s),'absolute multiplicity',sum(map(abs,s)))
print('d^7',d**7,'2d^7',2*d**7,'modulo 229',2*d**7%229)


# Recover the rotation operation from adjunction against an independent
# rational input basis x = h_num*z^i. Its defining linear system does
# not use the polynomial s, the cylinder multiplier or any sheet counts.
M=[[trace(mul(z(-i-j),bar(h_den),F)) for j in range(36)] for i in range(36)]
rhs=[-trace(mul(z(-i),bar(h_num),gamma,W)) for i in range(36)]
assert all(sum(x*y for x,y in zip(row,s))==t for row,t in zip(M,rhs))
def det(a):
    a=[list(r) for r in a]
    prev=sign=1
    for j in range(len(a)):
        k=next(k for k in range(j,len(a)) if a[k][j])
        if k!=j:a[k],a[j]=a[j],a[k];sign*=-1
        v=a[j][j]
        for i in range(j+1,len(a)):
            for k in range(j+1,len(a)):
                a[i][k],rem=divmod(v*a[i][k]-a[i][j]*a[j][k],prev)
                assert rem==0
        prev=v
    return sign*prev
print('Reverse trace determinant',det(M))
if opt.suite:
    sys.path.insert(0,str(opt.suite))
    from lean_wasm_suite.argon10_triage_and_firewall import ExactQFirewall
    from lean_wasm_suite.wasm_binary_toolchain import PurePythonWasmVM
    levels=[PurePythonWasmVM((opt.suite/'wasm_artifacts'/f).read_bytes()) for f in
        ('layer1_quotient_triage_v3.wasm','layer2_hypergraph_algebra_vm_v3.wasm')]
    got=ExactQFirewall().run_wasm_multiprime_linear_check(
        *levels,dict(A_q=M,b_q=rhs,mode='solve'))
    assert got['exact_Q_verified'] and got['rref_rank']==36
    assert tuple(map(Q,got['witness_exact_Q']))==s
    print('SEGFAULT multiprime WASM recovered all 36 coefficients from adjunction')
# The reverse equality at every translate. For external input x=z^i,
# c(p,q)=-Tr(x*W*z^(-p-q))/d^8; compare with the remaining sheet count.
for k in range(d):
    assert trace(mul(z(k),bar(r),F))==trace(mul(z(-k),W,sub(z(-76),z(-38))))
for k,l in allowed:
    for j in range(d):
        diff=(z(-k*(j+76)),z(-k*(j+38)))
        if k==l:assert sub(*diff)==mul(z(-k*j),sigma(gamma,k))
        else:assert diff[0]==diff[1]
print('114 translated adjunction equations, 54 coupled and nuisance labels checked')
# A nontrivial negative control: replacing the pushforward s by its conjugate
# or omitting the phase gives a different functional.
for bad in (bar(s),one,scale(-1,s)):
    assert any(sum(x*y for x,y in zip(row,bad))!=t for row,t in zip(M,rhs))
print('Wrong rotation convention, omitted phase and sign reversal rejected')

# Independent diagonal norm check of both computed Pham coefficients.
# For e_x = E_x delta in dimension two, the opposite pairing is -w_x/d^3.
for w,num0,den0,n in [(left2,scale(d*d,one),scale(2,sub(z(-11),z(11))),57),
                      (left3,scale(d*d,gamma),scale(3,sub(z(75),one)),38)]:
    assert mul(weight(w),num0,bar(num0))==scale(n*d**3,mul(den0,bar(den0)))
print('Curve Pham coefficients have opposite-pair intersections -57 and -38')
if opt.root:
    sys.path.insert(0,str(opt.root))
    from explicit_aux import factorization
    for q,w in [(2,left2),(3,left3)]:
        jac=factorization(q)
        vals={}
        for u in U:
            key=tuple(d-x*u%d for x in w)
            (term,)=((m[4],m[5],c) for m,c in jac.items() if m[:4]==key)
            vals[u]=term
        for u,(e,r0,b) in vals.items():
            ee,rr,bb=vals[d-u]
            assert e+ee==d//q and (r0+rr)%2==0
            assert b*bb*(2 if q==2 else -3)*(-1)**((r0+rr)//2)==(d//q)*d**5
        assert vals[1]==((46,1,-d**3//2) if q==2 else (13,0,d**3//3))
        print('Regenerated Jacobian C and i powers and integer for',w,vals[1],'all 36 translates checked')
