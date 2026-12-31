# For TBI · Degree 114 and the quintic projector scales

31 December 2026 · independent review of existing calculations. Please distinguish the signed-residue module, the Betti eigenspaces and the geometric cycle groups.

**Main update.** [The geometric argument and short transfers](FERMAT_114.md) give a replacement for the missing point data and a route to all three packets using only point and surface auxiliaries. The signed-profile calculation below is logically separate.

The [carrier reconstruction](carrier_review/README.md) addresses the missing incidence data discussed in [TBI's comparison](https://github.com/theblobinc/Witness-State-Theory/blob/4fc897114914037aae20e99c7452f5aaa68e0545/labs/wst-hodge-lab/docs/FERMAT-114-CARRIER-REALIZATION-20261231.md). Its reported $9/20$ is the coefficient of the **untwisted** carrier along the separator. The marked sum has coefficient $-81\gamma/5$. The factor $-36\gamma$ reconciles the separator values. An equality of cycles does not follow. The [period test](audit/period/AUDIT.md) fixes a marking, and [the surface search](SURFACE.md) turns the exact projected target into a normalized period of 1 on a specified twist.

## 1. The literature tuple matches one orbit exactly

Use the representatives in [Amendment 2](https://github.com/theblobinc/Witness-State-Theory/blob/b7173a0afaa186954e64e170a0930604d7195e7b/labs/wst-hodge-lab/docs/FERMAT-114-BRIDGE-AMENDMENT-2-20261231.md). For the first one
$$
71(1,7,78,79,86,91)\bmod114=(71,41,66,23,64,77).
$$
Sorting gives exactly $\rho=(23,41,64,66,71,77)$ from [Miranda, Movasati, Rufino and Villaflor, Table 4](https://arxiv.org/pdf/2609.27301#page=37). The inverse of 71 is 53. The unit is negative under $\chi_3$, so $V_\rho=-V_0$ in the signed profile convention. The other two representatives are in different permutation and unit orbits. None of this identifies two algebraic cycles.

## 2. The marked sum vanishes modulo standard profiles

A caution for [the proposed witness comparison, item 2](https://github.com/theblobinc/Witness-State-Theory/blob/6ff001d5b713525bb3157ba668b441b7bfa110ca/labs/wst-hodge-lab/docs/FERMAT-114-SHIODA-IDENTIFICATION-20261231.md). A Betti vector with cyclotomic coefficients has no automatic class in the integral tuple quotient. Even after removing the factor $-\gamma$ and passing to signed profiles, testing for a nonzero exceptional **coset** loses the signal.

Write $e_{-a}=-e_a$, $e_{57}=0$, $p(a)=\sum e_{a_i}$, $U=(\mathbf Z/114)^\times$ and let $A=s_{19}(1), B=s_{19}(2)$ as in [TBI's carrier test](https://github.com/theblobinc/Witness-State-Theory/blob/4b63e8f4e751717a453a5e2be188d6ab9f750ffe/labs/wst-hodge-lab/docs/FERMAT-114-CARRIER-SEED-TEST-20261231.md). For **each** representative $a$ the identity in the free signed module is

$$
V_a=\sum_{u\in U}\chi_3(u)p(ua)=8A+2B,
\qquad 9z_\lambda=4A+2B.
$$

In $A$ the term with residue 19 cancels $e_{-19}$. The remaining sum runs through the units congruent to 1 modulo 6. In $B$ the term with residue 38 cancels $e_{-38}$, leaving twice those unit residues as subscripts. Each representative contains four units congruent to 1 modulo 3, one double of such a unit, and one multiple of 6. Each of the four unit slots contributes $2A$ to the twist by pairing $u$ with $-u$. The doubled slot contributes $2B$. The remaining slot contributes zero by the unit 77, which is 1 modulo 19 and negative under $\chi_3$.

The second identity was checked by reconstructing the unique line perpendicular to all Hodge quadruple profiles in the Stickelberger kernel and normalizing the first representative's pairing to 2. The two vectors $A,B$ have disjoint supports and squared norms 18. Thus $z_\lambda^2=40/9$, the pairings with $A,B$ are $8,4$ and the pairing with $V_a$ is 72. With TBI's marking this gives $-72\gamma$ and $216$ after the additional factor $\gamma$. In particular the two seed families agree on this specific signed sum, even before quotienting by the quadruples.

**What the quotient detects.** The 72 admissible prime-19 pairs give four profiles $A,B,-B,-A$ according to the residues $1,2,4,5$ modulo 6. Each occurs 18 times. All 56 prime-2 and 72 prime-3 pairs have zero pairing. Hence the pairing on the integer span of these 200 generators is in $4\mathbf Z$, while each individual representative pairs to 2 and $\rho$ pairs to $-2$. Hermite normal form confirms that each individual representative has order exactly two modulo this lattice. The twisted sum has order one. Multiplying an order-two class by a nonzero even integer gives zero. Equality to such a multiple proves no exceptional identification.

This is a statement about the displayed signed lattice. The full tuple module requires its own map and treatment of the self-opposite residue. For geometric identification retain the actual ordered character line, its nonzero projector coefficient and Galois conjugates. The finite comparison above supplies the relabeling. The [short transfers](FERMAT_114.md) address nonvanishing on algebraic classes by a different argument.

## 3. A published source for the two standard characters

[Aoki, Theorem 2-1](https://projecteuclid.org/journals/journal-of-the-mathematical-society-of-japan/volume-39/issue-3/Some-new-algebraic-cycles-on-Fermat-varieties/10.2969/jmsj/03930385.pdf#page=4) gives a standard cycle for $p=19$, $m=114=19\cdot6$, $a=1$. This addresses $A$ in its native dimension. For $B$ start with $m=57=19\cdot3$, $a=1$ and pull back along coordinatewise squaring $X^{18}_{114}\to X^{18}_{57}$. Push-pull is the positive degree times the identity over $\mathbf Q$, and equivariance doubles each character entry. The cycles have codimension **nine** on dimension **eighteen**. This avoids relying solely on [MMRV, Prop. 3.7](https://arxiv.org/pdf/2609.27301#page=26) for these two characters. It supplies no codimension-two cycle on the fourfold.

## 4. The quintic scales

[Aljovin, Movasati and Villaflor Loyola, Theorem 1 and Table 1](https://arxiv.org/pdf/1711.02628#page=2) include $(n,d)=(4,5)$ with lattice rank 401 generated by planes. See the [journal article](https://doi.org/10.1016/j.jsc.2019.02.006). [TBI's F3 check](https://github.com/theblobinc/Witness-State-Theory/blob/b7173a0afaa186954e64e170a0930604d7195e7b/labs/wst-hodge-lab/docs/VERIFY-20261230-Q14-F3.md) asks for a specific computation.

For any matching of the six slots take the planes $L_u$ with phase $\epsilon\zeta^{u_j}$ on pair $j$, $\epsilon^5=-1$, $\zeta$ primitive fifth, $u\in(\mathbf Z/5)^3$. If $k$ pairs agree the intersection is empty for $k=0$, otherwise a clean $\mathbf P^{k-1}$. The excess Chern class is $c(T_X)c(T_{\mathbf P^{k-1}})/c(T_{\mathbf P^2})^2=(1+h)^k/(1+5h)$. The top coefficient gives $0,1,-3,13$ including the disjoint case. Removing $h^2/5$ gives the primitive kernel
$$K(u)=-\tfrac15\prod_{j=1}^3(1-5\,\mathbf 1_{u_j=0}).$$
Its Fourier transform is 25 for three nonzero frequencies and zero otherwise. Each one-coordinate sum is $-5$ for a nontrivial frequency and zero for the trivial frequency.

Choose a matching with opposite entries on each pair for every orbit. One matching works throughout each orbit. The diagonal action on the planes factors through the three phase differences. The full group projector on the chosen plane therefore agrees up to character inversion with $v_b=125^{-1}\sum_u\zeta^{-b\cdot u}[L_u]_{\rm prim}$. Translation invariance gives $v_b\cdot v_{-b}=25/125=1/5$. All other pairings vanish. In each orbit inversion consists of two transpositions. Thus **all 100 blocks** have determinant $1/625$ in this basis. Omitting the projector normalization gives pairing 3125. Other bases require the corresponding change of basis. The integral theorem cited above is separate.

## Replay

* [check_profiles.py](check_profiles.py) uses SymPy 1.13.2. It reconstructs the profile line directly from residue pair sums. [Output](logs/profile-audit.log).
* [check_quintic.py](check_quintic.py) uses standard Python. It checks all 125 Fourier frequencies by collecting the five phase coefficients and reducing by $1+\zeta+\cdots+\zeta^4=0$. [All 100 sectors](quintic-sectors.csv).
* The [replacement point construction](carrier_review/README.md) addresses the separate carrier issue V6. It does not recover the original unpublished supplement.
