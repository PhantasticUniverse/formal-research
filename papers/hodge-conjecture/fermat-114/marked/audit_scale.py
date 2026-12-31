"""Independent exact sample check for the second cylinder. Arguments: source root, scale.log."""
from fractions import Fraction as F
from math import prod
from itertools import permutations
from csv import DictReader
from sys import argv
from pathlib import Path
if not __debug__:
    raise RuntimeError("assertions required")
d=114
h=(-9,3,-4,2,8)
E=(0,1,0,-1,0)
m=((0,0,1,2),(0,0,3,0),(1,2,0,0),(2,0,0,1),(0,1,0,2))
def det(M):
    return sum((-1)**sum(i>j for k,i in enumerate(p) for j in p[k+1:])*prod(row[i] for row,i in zip(M,p)) for p in permutations(range(len(M))))
assert sum(h[i]*E[i] for i in range(5))==1
assert all(sum(a*b for a,b in zip(c,h))==0 for c in zip(*m))
assert det([[x-y for x,y in zip(row[:3],m[-1][:3])]+[d*e] for row,e in zip(m[:4],E)])==-d
with (Path(argv[1])/'pencil/forms.csv').open() as f:
    forms={int(r['j']):list(map(int,r['polynomial_in_ascending_order'].split())) for r in DictReader(f)}
lines=Path(argv[2]).read_text().splitlines()
assert len(lines)==18
for v in (F(1),F(2),F(5)):
    P=v**3+9*v**2+6*v+1
    D=1+4*v+3*v**2-2*v**3
    x=-v*D**8/P**9
    z=-P/D
    a,b=-x*z**6*(3*v+1),-x*z**3
    c=z**4*v
    dlog=(1/v+8*(4+6*v-6*v**2)/D-9*(3*v**2+18*v+6)/P)/d
    for line in lines:
        k,j,p,r=line.split()
        k,j=int(k),int(j)
        C=[-j*i%d for i in h]
        assert C==[(-k*i)%d for i in (39,63,68,80,92)]
        assert [sum(a*b for a,b in zip(C,row)) for row in zip(*m)]==[(int(s)+1)*d for s in p]
        e=C[1]-C[3]+j
        assert e%d==0
        M=[]
        for S in map(F,(1,2,3,4)):
            R,T=a+b*S,c+z*S
            assert T+x*T**3+R*S**2+R**2/x+S==0
            G=S**2+2*R/x
            H=1+3*x*T**2
            rhs=S*prod(y**int(l) for y,l in zip((R,S,T,1),p))
            M.append([rhs,G,S*G,H,S*H])
        dr=det([row[0:1]+row[2:] for row in M])/det([row[1:] for row in M])
        form=D**(8*j//d)*P**(-9*j//d)*sum(y*v**i for i,y in enumerate(forms[j]))
        assert dr/(1+3*x*c*c)*dlog*x**(e//d)==F(r)*form
    print("v",v,"all 18 second-cylinder constants agree")
