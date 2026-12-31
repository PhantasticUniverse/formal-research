"""Arithmetic control only. No hypersurface equation is certified here."""
from fractions import Fraction as Q
from math import comb

m = 114
e = 3
assert m % 4 == 2
N = 2 * comb(4, 2) * 3
assert N == comb(8, 3) - 2 * comb(5, 3) == 36
c1, c2 = 3 - m, 3 - 3*m + m*m
per_plane = e*e - e*c1 + c2
assert per_plane == m*m + 3
a = m*c2 - 1
assert a == (m-1)**3 and a > 1
print('rational parameters', N)
print('normal coefficients', c1, c2)
print('nodes on each plane', per_plane, 'total', 2*per_plane)
print('primitive pairings (scaled classes against planes)', a, -1, -1, a)
print('determinant', a*a - 1)
bound = 6*m*(m+2)**5 + 6*(m+2)**2*(2*m+2)
p = Q(bound, 2**64)
assert p < Q(1, 10**6)
print('bad polynomial degree at most', bound)
print('64-bit bad fraction at most', p)
base = bound + 1
degree = base**N
assert bound * sum(base**j for j in range(N)) == degree-1
assert all((j*j+1) % 3 for j in range(3))
print('Kronecker base', base, 'algebraic degree digits', len(str(degree)))
