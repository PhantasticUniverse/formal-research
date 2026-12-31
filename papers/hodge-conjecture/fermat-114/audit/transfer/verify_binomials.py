"""All primitive homogeneous binomial pairs of degree at most two in six slots."""
from itertools import combinations, permutations, product
from math import gcd

d = 114
p = 19
slots = range(6)
targets = ((1,7,78,79,86,91), (1,13,43,72,103,110), (1,13,43,80,102,103))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rows = [r for r in product(range(-2,3), repeat=6) if
            sum(r)==0 and sum(map(abs,r))<=4 and gcd(*r)==1
            and r > tuple(-x for x in r)]
    pairs = list(combinations(rows,2))
    assert len(rows)==120 and len(pairs)==7140
    subsets = [s for k in [1,2,3] for s in combinations(slots,k)]
    flags = [tuple(int(i in s) for i in slots) for s in subsets]
    allowed = [sum(1<<j for j,t in enumerate(flags) if dot(t,r)==dot(t,q)==0)
               for r,q in pairs]
    assert all(allowed)
    for a in targets:
        seen = set()
        for w in permutations(a):
            assert not any(dot(t,w)%d==0 for t in flags)
            assert all((x-y)%57 for x,y in combinations(w,2))
            good = sum(1<<j for j,t in enumerate(flags) if dot(t,w)%p)
            assert good.bit_count()==len(flags)-2
            bad = [j for j,mask in enumerate(allowed) if not (mask & good)]
            assert len(bad)==9
            seen.add(good)
            for j in bad:
                r,q = pairs[j]
                assert all(bool(x) != bool(y) for x,y in zip(r,q))
                detected = False
                for row in (r,q):
                    ends = [i for i,c in enumerate(row) if abs(c)==1]
                    assert len(ends)==2 and row[ends[0]]==row[ends[1]]
                    assert sum(c!=0 for c in row)==3
                    assert sum(w[i] for i,c in enumerate(row) if c)%p==0
                    scale = tuple(int(i==ends[0])-int(i==ends[1]) for i in slots)
                    assert dot(scale,r)==dot(scale,q)==0
                    detected |= bool(dot(scale,w)%p)
                assert detected
        assert len(seen)==10
        print(a, '720 permutations x 7140 pairs: 7131 direct + 9 disjoint per order')
    print('All 15,422,400 checks passed. Unit multiplication preserves each test.')

if __name__ == '__main__':
    check()
