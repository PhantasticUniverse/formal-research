"""Exact CM-type census for the degree-114 Fermat Jacobian. Python 3.10+."""
from collections import Counter
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions")
d = 114
U = tuple(a for a in range(1,d) if gcd(a,d)==1)
assert len(U) == 36
def move(S, u):
    return tuple(sorted(a*u%d for a in S))
def canonical(S):
    return min(move(S,u) for u in U)
def triple_type(w):
    S = tuple(u for u in U if sum(x*u%d for x in w)==d)
    assert len(S)==18 and set(S).isdisjoint(move(S,-1))
    return S

triples = {(a,b,(-a-b)%d) for a in range(1,d)
           for b in range(1,d) if (a+b)%d}
assert len(triples) == (d-1)*(d-2)
counts, examples = Counter(), {}
while triples:
    w = min(triples)
    orbit = {tuple(u*x%d for x in w) for u in U}
    assert orbit <= triples
    triples -= orbit
    S = canonical(triple_type(w))
    assert all(canonical(triple_type(v)) == S for v in orbit)
    counts[S] += len(orbit)
    examples.setdefault(S,w)

sizes, weights = Counter(), Counter()
rows = []
for S in sorted(counts):
    H = tuple(u for u in U if move(S,u)==S)
    degree = len(U)//len(H)
    assert degree % 2 == 0 and counts[S] % degree == 0
    mult = counts[S] // degree
    dim = degree // 2
    sizes[dim] += 1
    weights[dim] += mult
    rows.append((dim, mult, *examples[S], ':'.join(map(str,H)), ':'.join(map(str,S))))
assert sizes == {18:44, 9:10, 6:1, 3:1, 1:1}
assert sum(k*v for k,v in weights.items()) == 6328
only_quad = next(H for n,_,_,_,_,H,S in rows if n==1)
assert only_quad == ':'.join(str(a) for a in U if a%3 == 1)
print('dimension,multiplicity,a,b,c,stabilizer,canonical_type')
for row in sorted(rows):
    print(*row,sep=',')
