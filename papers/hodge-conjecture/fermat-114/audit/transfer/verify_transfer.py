"""Independent labelled-slot audit. Run with python3 -IB verify_transfer.py."""
from math import gcd
from itertools import permutations

m = 114
U = tuple(a for a in range(m) if gcd(a, m) == 1)
C = ((5,1,108), (25,57,32), (39,109,80), (43,82,103))
W = (1,108,25,57,39,80,43,103)
targets = ((1,7,78,79,86,91), (1,13,43,72,103,110),
           (1,13,43,80,102,103))

def act(u, w):
    return tuple(u*x % m for x in w)

def hodge(w):
    assert len(w) in range(2, 13, 2) and all(0 < x < m for x in w)
    assert {sum(act(u,w)) for u in U} == {m*len(w)//2}

# The entries in a deletion are one-based slot indices into the current word.
# Specifying permutations independently of residues catches repeated-letter errors.
prefix = [('-', (1,8), (5,109)), ('-', (5,9), (32,82))]
D = (3,57,60,108)
E = (25,39,63,101)
rows = [
    [('+', (), (3,37,75,113)), ('-', (1,12), (1,113)),
     ('-', (4,10), (39,75)), ('+', (), (54,60)), ('-', (7,3,10,1), D)],
    [('+', (), (13,101)), ('+', (), (51,63)), ('-', (3,5,12,10), E),
     ('+', (), (12,34,72,110)), ('-', (10,4), (34,80)),
     ('-', (8,7,3,2), (12,51,57,108))],
    [('+', (), (3,60,63,102)), ('-', (9,4,10,2), D),
     ('+', (), (13,101)), ('-', (2,3,7,10), E)],
]

def audit():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert len(U) == 36
    assert all(gcd(a,b,m)==1 for a,b,_ in C)
    for u in U:
        assert sorted(sum(act(u,w)) for w in C) == [m,m,2*m,2*m]
    orbit, ordered = set(), set()
    for i, moves in enumerate(rows):
        w = sum(C, ())
        hodge(w)
        for j, (op, indices, b) in enumerate(prefix + moves):
            hodge(b)
            if op == '+':
                w += b
            else:
                assert op == '-' and len(set(indices)) == len(indices)
                assert tuple(w[k-1] for k in indices) == b, (i, j, w, indices, b)
                w = tuple(x for k,x in enumerate(w,1) if k not in indices)
            hodge(w)
            if j == 1:
                assert w == W
        rep = targets[i]
        units = [u for u in U if sorted(w)==sorted(act(u, rep))]
        assert units == [[103],[1],[1]][i]
        perm = tuple(w.index(x)+1 for x in act(units[0],rep))
        assert tuple(w[k-1] for k in perm) == act(units[0], rep)
        print(i, "end", w, "read slots", perm, "unit", units[0],
              "inverse", pow(units[0], -1, m))
        for u in U:
            uword = act(u, rep)
            orbit.add(tuple(sorted(uword)))
            ordered.update(permutations(uword))
    assert len(orbit) == 108 and len(ordered) == 77760
    print(len(orbit), "multisets,", len(ordered), "ordered characters,",
          len(ordered)//len(U), "ordered rational packets including permutations")
    assert tuple(sorted(act(71, targets[0]))) == (23,41,64,66,71,77)
    assert (71 * 53) % m == 1
    vals = (152,-228,114,57,0,0,114,-456,-6)
    sizes = (21,20,24,92,57,16,19,19,19)
    assert gcd(m,*vals)==1 and sum(n*v for n,v in zip(sizes, vals))==0
    count = sum(n*gcd(v,m) for n,v in zip(sizes,vals))
    assert count == 23826 and m*(19+92+40+57)-count == -114

if __name__ == "__main__":
    audit()
