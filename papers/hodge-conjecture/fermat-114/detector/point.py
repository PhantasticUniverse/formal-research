"""A smooth incidence point and projection ranks at the marked germ over F_5."""
if not __debug__:raise RuntimeError("keep assertions on")
from math import prod
p=5
d=114
powers=((3,0,1,0),(1,1,5,0),(2,5,0,0),(0,0,0,2),(0,1,1,0))
seed=[[int(x) for x in y] for y in ("24044032","401","3010","2141022013001")]
def polymul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]=(v[i+j]+x*y)%p
    return v
def term(exps):
    a=[1]
    for r,k in zip(seed,exps):
        for _ in range(k):a=polymul(a,r)
    return a+[0]*(25-len(a))
def grad(i):
    g=[0]*25
    for e in powers:
        if e[i]:
            h=list(e);h[i]-=1
            g=[(x+e[i]*y)%p for x,y in zip(g,term(h))]
    return g
assert all(sum(t)%p==0 for t in zip(*map(term,powers)))
def reduce(rows):
    a=[list(row) for row in rows];n=len(a)
    j0=0;det=1;pivots=[]
    for j in range(len(a[0])):
        h=next((i for i in range(j0,n) if a[i][j]%p),None)
        if h is None:continue
        if h!=j0:a[h],a[j0]=a[j0],a[h];det=-det
        det=det*a[j0][j]%p
        inv=pow(a[j0][j],-1,p)
        a[j0]=[x*inv%p for x in a[j0]]
        for i in range(n):
            if i!=j0:a[i]=[(x-a[i][j]*y)%p for x,y in zip(a[i],a[j0])]
        pivots.append(j)
        j0+=1
    return a,pivots,det
cols=[([0]*j+grad(i))[:25] for i in (0,2,3) for j in range(len(seed[i]))]
a,piv,det=reduce(list(zip(*cols,[-x for x in grad(1)])))
assert piv==list(range(25)) and det==4
db=(a[0][-1],1,a[8][-1],a[12][-1])
assert db==(2,1,4,0)
print('first Jacobian determinant',det,'d/d beta at u=0',db)
class Dual:
    def __init__(self,x,v=(0,)*5):
        self.x=x%p
        self.v=tuple(a%p for a in v)
    def __add__(self,b):
        if not isinstance(b,Dual):b=Dual(b)
        return Dual(self.x+b.x,[x+y for x,y in zip(self.v,b.v)])
    __radd__=__add__
    def __neg__(self):return self*(-1)
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return b+(-self)
    def __mul__(self,b):
        if not isinstance(b,Dual):b=Dual(b)
        return Dual(self.x*b.x,[x*b.x+y*self.x for x,y in zip(self.v,b.v)])
    __rmul__=__mul__
    def __pow__(self,n):
        return Dual(pow(self.x,n,p),[n*pow(self.x,n-1,p)*a for a in self.v])
    def __truediv__(self,b):return self*b**(-1)
    def __repr__(self):return str((self.x,self.v))
A,B,C,Q=[Dual(term[0],(t,term[1],0,0,0)) for t,term in zip(db,seed)]
v,s,t=Dual(1,(0,0,1,0,0)),Dual(3,(0,0,0,1,0)),Dual(3,(0,0,0,0,1))
P=v**3+9*v**2+6*v+1
D=-(2*v+1)*(v**2-2*v-1)
X0,Y,X2,Z,X4=A**3*C,A*B*C**5,A**2*B**5,Q**2,B*C
U,V,W,I,R=[t*a for a in (P*(s+v),-v*(s+v)**3,v*(s+3*v+1)*s**2,-v*(s+3*v+1)**2,-D*s)]
X1=Y+U+V
X5=Z+W+R
F=U**3-27*Y*V*X1
G=R**2+4*W*X5
X=(X0,X1,X2,I,X4,X5)
assert all(a.x for a in (*X,Y,Z,U,V,W,R,P,D))
for h in [sum(X),X0+Y+X2+Z+X4,U+V+W+I+R]:assert h.x==0 and not any(h.v)
assert F.x==G.x==0
print('first powers',*[w.x for w in (X0,Y,X2,Z,X4)])
print('second powers',*[w.x for w in (U,V,W,I,R)])
print('target powers',*[w.x for w in X])
print('equation gradients beta u v s t',F.v,G.v)
def determinant(rows):
    assert all(len(row)==len(rows) for row in rows)
    _,pivots,det=reduce(rows)
    return det if len(pivots)==len(rows) else 0
assert (F.v,G.v)==((0,0,2,2,0),(0,4,2,2,2))
m=determinant([F.v[3:],G.v[3:]])
n=determinant([F.v,G.v]+[(X[i]/X0).v for i in (1,2,4)])
assert (m,n)==(4,4)
print('s,t minor',m,'target minor (1,2,4)',n)

# Recover the original second line and its parameter from the scaled powers.
x=-v*D**8/P**9
z=-P/D
S0=z**3*s
T0=z**4*(s+v)
R0=-x*z**6*(s+3*v+1)
c=t*P/z**4
assert (P.x,D.x,x.x,z.x,S0.x,T0.x,R0.x,c.x)==(2,1,2,3,1,4,4,1)
assert (x.x*3**15+2**18)%p
h=(-9,3,-4,2,8)
first=(X0,Y,X2,Z,X4)
second=(U,V,W,I,R)
def test_zero(w):
    assert w.x==0 and not any(w.v)
for a,b in zip(second,(T0,x*T0**3,R0*S0**2,R0**2/x,S0)):
    test_zero(a-c*b)
test_zero(prod(w**k for k,w in zip(h,second))-x)
print('P D x z S T R scale',P.x,D.x,x.x,z.x,S0.x,T0.x,R0.x,c.x)

# eta of order 456, eta^114=2. Addition only needed in the prime field.
order=4*d
assert next(i for i in range(1,19) if pow(p,i,order)==1)==18
def residue(e):
    assert e%d==0
    return pow(2,(e%order)//d,p)
eps,i,c2,c3=2,d,2,3
assert (residue(d*eps),residue(2*i),residue(57*c2),residue(38*c3))==(4,4,2,2)
Akeys=(1,25,43,57,102)
Bkeys=(39,63,68,80,92)
E={1:-138,25:6,43:0,57:2,102:1,39:6,63:3,68:6,80:3,92:4,
   11:0,103:-2,13:8,101:6}
slots=(*Akeys,*Bkeys,11,103,13,101)
values=(*first,*second,-X5,X5,X1,-X1)
assert len(E)==len(set(slots))==14
assert all(residue(d*E[j])==w.x for j,w in zip(slots,values))
roots=(281,70,387,1)
assert tuple(residue(d*r) for r in roots)==tuple(w.x for w in (A,B,C,Q))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
assert all((dot(roots,row)-E[j])%order==0 for row,j in zip(powers,Akeys))
def raw(e):
    assert (e[11]-e[103]-eps)%order==(e[13]-e[101]-eps)%order==0
    a,b,g=(residue(38*e[j]) for j in (25,63,101))
    assert (a,b,g)==(4,2,4) and (a+b+g)%p==0
    assert (a*a+b*b+g*g-a*b-a*g-b*g)%p!=0
    assert (3*e[39]-e[25]-e[63]-e[101]-c3)%order==0
    a,b,g=(residue(57*e[j]) for j in (11,68,57))
    assert (a,b,g)==(1,3,2) and (a+b-residue(i)*g)%p==0
    assert (a+b+residue(i)*g)%p!=0
    assert (2*e[92]-e[11]-e[68]-c2)%order==0
    q=dot(h,[e[j] for j in Bkeys])
    assert residue(d*q)==x.x
    return q
q=raw(E)
assert q==-31
# Change the second quotient coordinate without altering powers or first block.
shifts={63:3,101:-3,13:-3,80:-4}
for r in range(d):
    e={j:E[j]+4*r*shifts.get(j,0) for j in E}
    assert all(residue(d*e[j])==w.x for j,w in zip(slots,values))
    assert (raw(e)-q-4*r)%order==0
print('raw phases pass, initial q exponent',q,'second q choices',d)
