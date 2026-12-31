"""Local Cartier constraints at the degree-114 marked germ."""
import argparse,sys,csv
from fractions import Fraction as Q
from math import gcd,prod,factorial
from pathlib import Path
if not __debug__:raise RuntimeError("keep assertions on")
a=argparse.ArgumentParser()
a.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[1])
a.add_argument('--length',type=int,default=27)
a.add_argument('--suite',type=Path)
opts=a.parse_args()
assert opts.length>=27
sys.path.insert(0,str(opts.root/'centres'))
from curve_jets import pad,rows,seed,weights,labels,ex,matvec,moddet,inverse,alpha,rank
p=5
d=114
K=[k for k in labels if gcd(k,d)==1]
assert len(K)==18
def jets(n):
    # Affine equations in the twenty-five unknowns A,C,Q. Compute
    # E J=(C'(0) e0^t - A'(0) e8^t)/(2 Q(0)), xi_k= E [u M_k].
    terms=[[r] for r in seed]
    cache={}
    def mon(e,r):
        key=e,r
        if key not in cache:
            j=next((i for i,v in enumerate(e[:4]) if v),None)
            value=[0]*25
            if j is None:value[0]=int(r==0)
            else:
                e0=list(e);e0[j]-=1;e0=tuple(e0)
                for h in range(r+1):
                    f=terms[j][h]
                    if not any(f):continue
                    g=mon(e0,r-h)
                    for l,b in enumerate(f):
                        if b:
                            for i,c in enumerate(g[:25-l]):value[l+i]+=b*c
            cache[key]=[x%p for x in value]
        return cache[key]
    def residual(r):
        return [sum(z)%p for z in zip(*(mon(e,r) for e in rows))]
    T=[];E=[]
    idx=[(i,l) for i in (0,2,3) for l in range(weights[i]+1)]
    for r in range(n):
        if r:
            for i in range(5):terms[i].append([int(i==1 and r==1)]+[0]*weights[i])
            z=matvec(inv,[-x for x in residual(r)])
            for (i,l),x in zip(idx,z):terms[i][r][l]=x
            for key in list(cache):
                if key[1]==r:del cache[key]
        assert not any(residual(r))
        g={}
        for i in (0,2,3):
            v=[0]*25
            for e in rows:
                if e[i]:
                    a=list(e);a[i]-=1
                    v=[x+e[i]*y for x,y in zip(v,mon(tuple(a),r))]
            g[i]=[x%p for x in v]
        T.append([([0]*l+g[i])[:25] for i,l in idx])
        if r==0:
            assert moddet(T[0])==4
            invt=inverse(T[0])
            inv=list(zip(*invt))
        b=[0]*25
        b[0]=terms[2][r][1]
        b[8]=-terms[0][r][1]
        # Solve first for (2Q)E.
        for l in range(r):
            b=[x-y for x,y in zip(b,matvec(T[r-l],E[l]))]
        E.append(matvec(invt,b))
        assert matvec(T[0],E[r])==[x%p for x in b]
    mult=[2*r[0] for r in terms[3]]
    out={}
    for k in labels:
        t=[]
        for r in range(n):
            y=sum(sum(x*z for x,z in zip(E[r-l][1:],mon(ex(k),l))) for l in range(r+1))
            t.append((y-sum(mult[r-i]*z for i,z in enumerate(t)))*pow(mult[0],-1,p)%p)
        out[k]=t
    assert out[1][0]==4
    if n>=27:assert len(rank([out[k][:27] for k in labels])[0])==27
    return out

def mul(a,b):
    y=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,c in enumerate(b):y[i+j]+=x*c
    return [x%p for x in y]
def qmod(x):
    x=Q(x)
    return x.numerator*pow(x.denominator,-1,p)%p
with (opts.root/'pencil/forms.csv').open() as f:
    tab={int(row['j']):row for row in csv.DictReader(f)}
R={j:int(tab[j]['dimension']) for j in tab}
selected={(-17*k)%d:k for k in K}
A={};W={}
for j in selected:
    w=list(map(int,tab[j]['polynomial_in_ascending_order'].split()))
    t=list(map(qmod,tab[j]['projector_by_rows'].split()))
    m=R[j]
    l=next(i for i,x in enumerate(w) if x%p)
    A[j]=[x*pow(w[l],-1,p)%p for x in t[m*l:m*l+m]]
    W[j]=w
    assert sum(u*v for u,v in zip(A[j],w))%p==1
    assert [x*y%p for x in w for y in A[j]]==t

def c2(j):
    t=j*pow(p,-1,d)%d
    e=(p*t-j)//d
    f=[0]*e+[(-1)**e]
    for m,fac in [(8,[1,4,3,-2]),(-9,[1,6,9,1])]:
        z=m*j//d + m*e-p*(m*t//d)
        assert 0<=z<p
        for _ in range(z):f=mul(f,fac)
    mat=[]
    for i in range(R[j]):
        v=([0]*i+f)[p-1::p]
        assert not any(v[R[t]:])
        mat.append((v+[0]*R[t])[:R[t]])
    return t,mat

def analyse():
    n=opts.length
    F=jets(p*n)
    print('First curve Taylor length',p*n,'vs',n,'Cartier rows')
    print('Second curve regular forms',sum(R.values()))
    edges={}
    checks=[]
    for j in range(1,d):
        t,M=c2(j)
        if t not in selected:continue
        y=[sum(x*z for x,z in zip(v,A[t]))%p for v in M]
        if j not in selected:
            assert not any(y)
            continue
        k=selected[j];l=selected[t]
        assert l==k*pow(p,-1,d)%d
        c=sum(x*z for x,z in zip(W[j],y))%p
        assert y==[x*c%p for x in A[j]]
        assert c
        edges[k]=(l,c)
    for k in K:
        v=F[k][p-1::p]
        if k not in edges:
            assert not any(v)
            print(k,'killed')
            continue
        l,c=edges[k]
        w=F[l][:n]
        i=next(i for i,x in enumerate(w) if x)
        b=v[i]*pow(w[i],-1,p)%p
        assert b and v==[b*x%p for x in w],(k,l,b,v,w)
        e=[p*(l*x%d)//d for x in alpha]
        assert sum(e)==2*(p-1)
        fact=prod(factorial(z) for z in e)%p
        assert b*fact%p==1
        print(k,l,b,c,c*pow(b,-1,p)%p,'first usable row',i)
    assert len(edges)==14
    assert sorted(set(K)-edges.keys())==[17,37,43,65]
    depths={}
    for start in sorted(set(K)-{l for l,_ in edges.values()}):
        path=[start]
        while path[-1] in edges:path.append(edges[path[-1]][0])
        print('chain',path)
        for d0,k in enumerate(path):
            assert k not in depths
            depths[k]=d0
    assert sorted(depths)==K
    total=0
    for j in range(1,d):
        t,M=c2(j)
        for i,row in enumerate(M):
            for u in range(n):
                v=[0]*len(K)
                if j in selected:
                    k=selected[j]
                    v[K.index(k)]=A[j][i]*F[k][p*u+p-1]%p
                if t in selected:
                    l=selected[t]
                    if j in selected:assert depths[l]==depths[k]+1
                    v[K.index(l)]=-sum(x*y for x,y in zip(row,A[t]))*F[l][u]%p
                total+=1
                if any(v):
                    x=next(z for z in v if z)
                    checks.append(tuple(a*pow(x,-1,p)%p for a in v))
    H=sorted(set(checks))
    print('full system',total,'rows,',len(checks),'nonzero,',len(H),'normalized distinct, rank',len(rank(H)[0]))
    assert total==334*n and len(H)==len(rank(H)[0])==14
    terminals=sorted(set(K)-edges.keys())
    B=H+[[int(k==l) for k in K] for l in terminals]
    assert moddet(B)
    V=inverse(B)
    print('labels',*K)
    for j,l in enumerate(terminals):
        b=[0]*14+[int(i==j) for i in range(4)]
        y=matvec(V,b)
        assert matvec(B,y)==b
        if opts.suite:assert wasm5(B,b)==y
        print('basis from',l,*y)
    assert matvec(H,[1]*18)!=[0]*14
    for i in range(18):
        e=[int(k==i) for k in range(18)]
        assert any(matvec(H,e))==(K[i] not in (37,65))
    if opts.suite:print('SEGFAULT WASM direct F5 rank 18 and all 4 anchored solves verified')
def wasm5(A,b):
    sys.path.insert(0,str(opts.suite))
    from lean_wasm_suite.wasm_binary_toolchain import PurePythonWasmVM
    first,second=[PurePythonWasmVM((opts.suite/'wasm_artifacts'/f).read_bytes()) for f in
        ('layer1_quotient_triage_v3.wasm','layer2_hypergraph_algebra_vm_v3.wasm')]
    n=len(A)
    for i,row in enumerate(A):
        for j,v in enumerate(row):second.write_i32(0x010000+4*(i*n+j),v%p)
        second.write_i32(0x051000+4*i,b[i]%p)
    second.write_i32(0x0220,1)
    first.call_export('init_quotient_router',8,32768,24576,10000)
    first.call_export('emit_l2_program',1,n,n,p)
    second.memory[0:0x200]=first.memory[0x4000:0x4200]
    assert second.call_export('run_vm',512)>=0
    assert second.read_i32(0x0208)==n
    x=[second.read_u32(0x050000+4*j) for j in range(n)]
    assert matvec(A,x)==b
    return x
if __name__=='__main__':analyse()
