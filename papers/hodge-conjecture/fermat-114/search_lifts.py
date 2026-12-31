"""Optional search. Its output is checked independently using the standard library."""

from collections import Counter
from itertools import combinations_with_replacement
from math import gcd
import pulp as lp

units = [u for u in range(114) if gcd(114, u) == 1]
B = (5, 1, 108, 25, 57, 32, 39, 109, 80, 43, 82, 103)
R = ((1, 7, 78, 79, 86, 91), (1, 13, 43, 72, 103, 110), (1, 13, 43, 80, 102, 103))
blocks = [(i, 114 - i) for i in range(1, 58)]
for x, y, z in combinations_with_replacement(range(1, 114), 3):
    w = 228 - x - y - z
    if not z <= w < 114 or x + w == 114:
        continue
    b = (x, y, z, w)
    if all(sum(u * a % 114 for a in b) == 228 for u in units):
        blocks.append(b)
print(len(blocks))
for i, a in enumerate(R):
    opts = [(u, tuple(u * x % 114 for x in a)) for u in units if u % 3 == 1]
    m = lp.LpProblem("lift", lp.LpMinimize)
    lhs = lp.LpVariable.dicts("l", range(len(blocks)), 0, cat="Integer")
    rhs = lp.LpVariable.dicts("r", range(len(blocks)), 0, cat="Integer")
    sel = lp.LpVariable.dicts("s", range(len(opts)), cat="Binary")
    m += lp.lpSum(len(b) * (lhs[j] + rhs[j]) for j, b in enumerate(blocks))
    m += lp.lpSum(sel.values()) == 1
    for t in range(1, 114):
        m += lp.lpSum(
            b.count(t) * (lhs[j] - rhs[j]) for j, b in enumerate(blocks) if t in b
        ) + B.count(t) == lp.lpSum(b.count(t) * sel[j] for j, (u, b) in enumerate(opts))
    status = m.solve(lp.PULP_CBC_CMD(msg=False, timeLimit=12))
    print(lp.LpStatus[status])
    if status != 1:
        continue
    left_blocks = [b for j, b in enumerate(blocks) for _ in range(round(lhs[j].value()))]
    r = [b for j, b in enumerate(blocks) for _ in range(round(rhs[j].value()))]
    ((u, w),) = [opt for j, opt in enumerate(opts) if sel[j].value() > 0.5]
    assert Counter(B + sum(left_blocks, ())) == Counter(w + sum(r, ()))
    print(i, u, left_blocks, r, len(B + sum(left_blocks, ())), flush=True)
