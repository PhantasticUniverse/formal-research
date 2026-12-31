"""Arithmetic only for the degree bound and the 334-point trace test."""
from fractions import Fraction as Q
from math import gcd
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from mixed_probe import A, B, D as d, G, units, trace

if not __debug__:
    raise RuntimeError("turn on assertions")

# Recompute the cyclotomic product by cyclic shifts, including coincidences.
terms = [1]+[0]*(d-1)
for j in A+B:
    terms = [x-terms[(i-j)%d] for i,x in enumerate(terms)]
assert sum(terms[j]*trace(j) for j in range(d)) == G[0] == 532
assert all(sum((u*i)%d for i in A+B) == 5*d for u in units)

for j in (A+B)*3:
    terms = [x-terms[(i-j)%d] for i,x in enumerate(terms)]
power_trace = sum(terms[j]*trace(j) for j in range(d))
assert power_trace == 2*199544080 < 2*119**4
print("half trace W^4", power_trace//2, "less than 119^4",119**4)

# On the generic curve h has degree a. Its square on the family has degree b.
delta = 7**25
a = 24*d**2
b = 2*7*24*d*delta
c1, c2 = 5-d, 10-5*d+d*d
# Coefficients on E, in H^2, H B, B^2 with B=H-E.
terms_E = (Q(c2,4)-Q(c1,2)+1, Q(c1,2)-2, Q(1))
assert terms_E[0] > 0 and terms_E[1] < 0
bound_I = max(map(abs,terms_E))*6*a*b
# B0 = 2(I0-I38). Use the distinct one-sided bounds.
bound_B0 = 2*(max(terms_E)-min(terms_E))*6*a*b
bound_e = Q(3,d**3)*119*bound_B0
assert bound_e == 149225040845385611666266849347072
print("coefficient curve degree at most",delta)
print("a",a,"b at most",b)
print("excess coefficients",*(str(t) for t in terms_E))
print("absolute intersection bound",bound_I)
print("B0 at most",bound_B0)
print("trace W",G[0],"e at most",bound_e)
print("positive multiples of 114 to consider",bound_e//d)

# Riemann-Hurwitz for the genus of C2.
orders = [1,8,8,8,-9,-9,-9,2]
genus = 1-d+sum(d-gcd(d,t) for t in orders)//2
assert genus == 334
print("second curve genus and generic divisor degree",genus)
