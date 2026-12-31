# A universal degree-product bound from the 19th roots

**Result.** In the full-lift setting of [A quadratic model and a lattice of possible periods](../../surface/lead/QUADRATIC.md), §§2–3, nonzero projection forces
$$
n_u n_v\ge83
$$
over $\mathbf C$. This replaces the earlier lower bound 48. It applies wherever the same conjugate norm inequality holds. The stronger bound 160 for a quadratic period is unaffected. Only the last arithmetic step of the earlier argument changes.

Let $K=\mathbf Q(\zeta_{114})=\mathbf Q(\omega,\xi)$ with $\omega=e^{2\pi i/3}$ and $\xi=e^{2\pi i/19}$, and $K^+$ its real subfield. The inputs from the period and integrality calculation are
$$
U=wB\bar B\in\mathcal O_{K^+},\quad
B\in\mathcal O_K\setminus\{0\},\quad
0<12\sigma(U)\le n_u n_v
$$
for every real embedding. Here $w$ is the product of the six differences from 1, with $|N_{K/\mathbf Q}(w)|=19^2$ and $w$ divisible by $1-\xi$. Positivity gives $N_{K^+/\mathbf Q}(w)=19$. We make no parity assumption on the valuation of $B\bar B$ above 19. Conjugation exchanges the two primes of $K$ there.

## A short integral Fourier expansion

Write $U=\omega A(\xi)+\omega^2 A(\xi^{-1})$ with $A(X)=\sum_{j=0}^{18}c_j X^j$ integral. Indeed $\mathcal O_K=\mathbf Z[\xi,\omega]$ and $\omega,\omega^2$ form a basis over $\mathbf Z[\xi]$. Reality identifies the two coefficients by conjugation. Modulo $1-\xi$ the displayed expression is $-A(1)$, so $19\mid A(1)$. Subtracting an integer multiple of $1+X+\cdots+X^{18}$ gives the unique choice with $\sum c_j=0$.

The eighteen conjugates $U_r$ are obtained with $\omega$ fixed and $\xi$ replaced by $\xi^r$ for $1\le r\le18$. We may include $r=0$ in sums because $U_0=0$. Orthogonality of the 19th roots gives, with $k=-c_0$,
$$
\sum_r U_r=19k,\qquad
\sum_r U_r^2
=19\sum_j(2c_j^2-c_j c_{-j})
=19\left(k^2+2\sum_{j=1}^9(c_j^2+c_{-j}^2-c_j c_{-j})\right).
$$
Indices are taken modulo 19. If $n_u n_v\le82$, positivity and $12\sum U_r^2\le82\sum U_r$ give $1\le k\le6$ and
$$
\sum_{j=1}^9(c_j^2+c_{-j}^2-c_j c_{-j})
\le \left\lfloor\frac{82k-12k^2}{24}\right\rfloor\le5 .
$$

The [exact verifier](check_fourier.py) enumerates multisets of nonzero pairs $(a,b)=(c_j,c_{-j})$ whose entries sum to $k$ and whose costs $a^2+b^2-ab$ fit this bound. Every entry has absolute value at most 2 since the cost is at least three quarters of either square. The sum remaining in absolute value cannot exceed twice the remaining cost. To justify the symmetry reduction, take the least triple $(a^2+b^2-ab,a,b)$ over all nonzero pairs **and both orientations**. Scale its index to 1 modulo 19. Other orientations can change, but none can give a smaller triple. Thus the first pair in the sorted list can be placed at 1. Every other pair is placed in all available positions from 2 to 9. This covers all orbits even though some placements repeat.

Each term $\omega\xi^{rj}+\omega^2\xi^{-rj}$ is $2\cos(2\pi(19+3rj)/57)$. The verifier bounds it by integer intervals of radius $2/10^{10}$ using alternating sums in Machin's formula, the cosine Taylor polynomial through degree 26 with degree-28 error bound, and the Lipschitz bound 1 for cosine. It discards a vector only if some interval is disjoint from $(0,82/12]$. The surviving orbits have the following representatives, with $h_j=\xi^j+\xi^{-j}$.

| $k$ | $U$ | $N_{K^+/\mathbf Q}(U)$ |
|---:|---|---:|
| 2 | $2-h_9$ | $19^2$ |
| 4 | $4-h_6-h_7$ | $(19\cdot37\cdot113)^2$ |

Both are symmetric in the coefficient pairs, so $U=-A(\xi)$ belongs to $E=\mathbf Q(\xi+\xi^{-1})$. The verifier takes a determinant on $\mathbf Q(\xi)$, giving exactly the same norm as on $K^+$ since both extensions of $E$ have degree two.

## Why neither orbit occurs

**The second orbit.** In $E$ its norm contains 113 to the first power, so it has valuation one at some prime above 113. There is no ramification at 113 in $K$. Since $113\equiv-1\pmod{57}$, Frobenius is complex conjugation and fixes every prime over 113. Thus $B\bar B$ has even valuation there, whereas $w$ is a unit. This contradicts the valuation one.

**The first orbit.** Taking norms of $U=wB\bar B$ gives $N_{K/\mathbf Q}(B)=19$. We show there is no such integer. The two primes over 19 in $K$ are totally ramified of index 18 over the two primes in $\mathbf Q(\omega)$, by the splitting of 19 modulo 3 and total ramification in $\mathbf Q(\xi)$. Therefore $(B)$ would be one of them, and $\alpha=B/\bar B$ would have valuations $1,-1$ there and zero elsewhere.

Let $\tau$ generate $\mathrm{Gal}(K/\mathbf Q(\omega))$, acting by $\xi\mapsto\xi^g$ with $g$ primitive modulo 19. Since it preserves both primes, $\tau(\alpha)/\alpha$ is a unit. Every conjugate has absolute value one, so it is a root of unity. The roots of unity in $K$ form $\mu_{114}=\mu_6\mu_{19}$ by the cyclotomic degree formula. Multiplying $\alpha$ by a suitable $\xi^j$ changes the quotient by $\xi^{(g-1)j}$ and kills its $\mu_{19}$ factor. Consequently $(\xi^j\alpha)^6\in\mathbf Q(\omega)$. Its valuations above 19 are $6,-6$, contradicting divisibility by 18.

This proves the bound. Run `python3 -IB check_fourier.py` in this directory. The check uses only standard-library integer and rational operations. Neither the enumeration nor the proof asserts that the new bound is attained.

## One geometric intersection detects a nonzero projection

There is a direct geometric meaning for $k$ that does not require applying the character projector. Use the full lift $Z$ with integral multiplicities on the quadratic model, write $e=\deg Z/d^2$, $d=114$, and take
$$
I_j=d^{-3}\, Z\cdot(g_0^j)_* Z .
$$
These are intersection products in the smooth fourfold. Excess components must be included. The following formula also allows a zero projected class.

The full lift has primitive part in just the marked packet, by deck invariance and the nonunit character exclusions of the quadratic-model calculation. The ambient part is $(\deg Z/d)H^2$. Its self-pairing is $d^3 e^2$. On the primitive part use the marked Pham pairing $N^{-1}\mathrm{Tr}_{K/\mathbf Q}(wz\bar z\zeta^j)$, with $N=d^5$ and $wz\bar z=d^8 C$, $C=12U$. We obtain
$$
I_j=e^2+\mathrm{Tr}_{K/\mathbf Q}(C\zeta^j),\qquad
\boxed{\displaystyle k=\frac{e^2-I_{57}}{456}}.
$$
Indeed $\zeta^{57}=-1$, and the full trace of $C$ is twice its real trace, namely $2\cdot12\cdot19k$. Thus a **single unprojected intersection** with the antipodal translate detects nonvanishing exactly. The quotient is a nonnegative integer. If it is positive it is at least 2. For $k=1$, Fourier inversion at any nonzero index $j$ would give
$$
|\omega c_j+\omega^2 c_{-j}|=\left|\frac1{19}\sum_{r=1}^{18}U_r\xi^{-rj}\right|<1
$$
by strict triangle inequality. Its square is the integral pair cost, forcing every pair to vanish, inconsistent with $\sum c_j=0$.

On the quadratic model suppose the normalized period $q\in F=\mathbf Q(\sqrt{57})$, and write $C=a+b\sqrt{57}$. Then the same intersection and one ordinary rotation recover $C$ by the formulas
$$
a=(e^2-I_{57})/36,\qquad b=(e^2-I_1-a)/57.
$$
Here $\mathrm{Tr}_{K/\mathbf Q}(\zeta)=-1$ and $\mathrm{Tr}_{K/\mathbf Q}(\sqrt{57}\,\zeta)=-57$, checked by expanding the positive sine product for $\sqrt{57}$ in the verifier. In particular for the lattice parameters of the quadratic model,
$$
k=9(x^2+3y^2),\qquad
q^2=\frac{a+b\sqrt{57}}{722(19-\sqrt{57})h_i},\qquad (h_0,h_1,h_2)=(1,36,12).
$$
This determines the period up to sign using only the degree and two unprojected intersection products. A sign-sensitive datum, for instance the sign of the two-plane trace at one regular fibre, still distinguishes opposite nonzero classes. This is a test on a proposed full lift. No such exceptional surface has been produced by these calculations.
