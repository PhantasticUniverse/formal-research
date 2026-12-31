# The rank-426 equality case

This is a statement about the cap action on **formal characters**, over $\mathbf C$. It refines a search in the 16-dimensional spin model. It does not assert the existence of an object attaining a given Ext dimension.

Let $v=r+F+k_3+k_4+\cdots$ after killing the first class by an exponential twist and scaling the second component to $F=F(7)$. Here $k_j$ has bidegree $(j,j)$. Assume $r\ne0$, $k_3=x\theta^3+y\theta F$ and the higher terms are $\mathrm{Spin}(7)$-invariant in the compact isotropy representation below. These hypotheses hold for invariant characters of the full rank-nine spin group in this model. Indeed the complex spin representation of type $B_4$ occurs twice in $H^1$. [response.py](response.py) computes invariant multiplicities 1, 2, 2 in degrees 2, 4, 6 by the alternating Weyl sum. The two displayed sextic tensors are independent.

For $H^{1,0}=U$ and $H^{0,1}=\bar U$, use the 496-dimensional space of operators

$$
D=\beta\wedge+L_\xi+\iota_p,\qquad
(\beta,\xi,p)\in\Lambda^2\bar U\oplus(\bar U\otimes U^*)\oplus\Lambda^2 U^* .
$$

**Result.** The map $D\mapsto Dv$ has rank at least 426. Equality holds precisely for

$$
v=e^{y\theta}\left(8/y^2-(8/y)\theta+F+4\theta^2\right),\qquad y\ne0.
$$

Thus $w=(8,-8\theta,c_a+3\theta^2,0,\ldots)$ is the representative at $y=1$ after undoing the twist. Uniqueness here includes the displayed normalization and the degree rescaling. At $k_3=0$ the minimum instead is 453. The rank-zero vector consisting of $F$ alone also has rank 453.

For actual perfect complexes on an abelian variety these are lower bounds on second self-Ext, by [Buchweitz–Flenner, Corollary 6.3.2](https://arxiv.org/pdf/math/0606730v1) and [Calaque–Rossi–Van den Bergh, Theorem 1.4](https://arxiv.org/pdf/0904.4890v3). The Todd class is one. The cap map factors through self-Ext, and nonzero rank splits off 120 scalar dimensions via trace. Conjugation by the exponential of a $(1,1)$-class preserves the full operator space by the contraction rule. The trace-free lower bounds are therefore 306 and, for $k_3=0$, 333. In particular the ordinary derivative rank 248 cannot by itself be the trace-free dimension here.

## Coordinates and finite checks

Write $U=\Delta_7\otimes W$ with dimensions $8,2$. Use a barred frame scaled by $i$ so that $\theta=\sum e_i b_i$. In the real quaternion basis of [SEEDS.md](SEEDS.md), take unit holomorphic tangent vectors $(1+i\mathbf i)/\sqrt2,(\mathbf j+i\mathbf k)/\sqrt2$ on each slot. Before the barred rescaling, $I$ has mixed entries $i\,\mathrm{Id}$ and $M_a$ has mixed entries $m_a\otimes1$. The other two Kähler forms have holomorphic parts proportional to the standard paired form $j$ with coefficients of modulus one differing by a factor of $i$. Thus $-F(q)$ relative to $\theta^2$ has Hermitian matrix

$$
H_q=\mathrm{Id}+2jj^t+\sum_{a\le q}\Lambda^2(m_a\otimes1_2)
$$

on increasing pairs. Here $j$ is the vector of upper entries of $1_8\otimes\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$. In the scaled frame the coefficient matrix of $F$ in order $e e b b$ is $2H_7$, since $\theta^2$ has matrix $-2\,\mathrm{Id}$.

Label the bivector summands by $A=7\otimes S$, $B=21\otimes S$, $C=35$, $Z=1$, where $S=\mathrm{Sym}^2 W^*$. These follow from $\Lambda^2\Delta_7=7+21$ and $\mathrm{Sym}^2\Delta_7=1+35$. The explicit 7 and 21 bases are $m_a$ and $m_a m_b$ for $a<b$. Symmetric trace-free matrices give 35. Equivalently these are Clifford degrees one, two and three in the endomorphisms of the eight-dimensional spin module, hence inequivalent irreducibles. Clifford rotations act on the generators as on the seven-vector. The commuting $\mathrm{SL}_2$ acts on the two-dimensional factor and dually on the barred factor. It preserves $\theta$ and $F$ as the formula for $H_7$ shows.

Identify $p$ with a skew matrix. Write $p^\flat$ for the barred pair with the same entries, $L_p=\sum p_{ij} b_j\wedge\iota_i$ and $\iota_p=\sum_{i<j}p_{ij}\iota_j\iota_i$. Set $X=L_p F$, $Y=\iota_p\theta^3$, $U'=\iota_p(\theta F)$. The code checks on full bases that $\iota_pF=d p^\flat$ and $U'=X-tY$.

| Summand | $d$ | $t$ |
|---|---:|---:|
| $A$ | −8 | $-4/3$ |
| $B$ | 8 | $4/3$ |
| $C$ | 0 | 0 |
| $Z$ | 48 | 8 |

For the first three rows $X,Y$ are independent as intertwining maps, by nonzero minors. For $Z$, $X=0$ and $Y\ne0$. The ordinary map $\xi\mapsto L_\xi F$ has rank 248. A minor modulo 1009 supplies the lower bound. The seven independent $m_a\otimes j_2$ and the scalar skew block $Z$ supply the opposite bound, with $j_2$ the alternating two-by-two matrix above. The ordinary domain is the direct sum of the skew part just tabulated and the symmetric part $(1+35)\otimes S+7+21$, using the alternating identification of the two-dimensional factors. Thus the partners in the table are the only ordinary summands of the same type under the product group.

## Proof of the minimum

A kernel vector satisfies in degree two $\beta=-\iota_pF/r$. In degree four it satisfies $L_\xi F+\iota_p k_3=0$. When $k_3\ne0$ the table permits at most one extra summand, namely the row with $x=ty$. This adds 21, 63, 35 or 1 dimensions respectively to the eight ordinary kernel directions. These are kernel bounds at the first two degrees, where the entire action remains equivariant under the product group.

Only row $B$ can reach 70. The ordinary vector from the one-dimensional skew summand alone fails in degree six, since its actions on $\theta^3,\theta F$ are independent. Therefore the kernel has dimension at most 70. Equality forces projection onto all of $B$ and a seven-dimensional kernel of that projection. Higher terms need only be $\mathrm{Spin}(7)$-invariant here. By complete reducibility and the absence of maps from 21 to 7 or 1, equality forces the operators

$$
\iota_p-yL_p-(8/r)p^\flat\wedge,\qquad p\in B,
$$

to kill $v$. Conjugate by $e^{-y\theta}$ on the left and its inverse on the right. The operators become $\iota_p+(y^2-8/r)p^\flat\wedge$. Indeed $\iota_i$ changes to $\iota_i+y b_i\wedge$.

Write $v'=e^{-y\theta}v$. Its second component is $F+(ry^2/2)\theta^2$. If $y^2-8/r\ne0$, the degree-six equations would give a tensor of bidegree $(4,4)$ $T$ with

$$
\iota_p T=(\iota_p F)F\quad (p\in B).
\tag{1}
$$

Here one absorbs the $\theta^2$ term by a multiple of $\theta^4$, since $\iota_p\theta^4=-12p^\flat\theta^2$, and rescales. The first inconsistency certificate below excludes (1). Consequently $ry^2=8$. Now every $p\in B$ kills $v'$ by contraction. The products $B\wedge U^*$ span all 560 holomorphic triples, verified by a full minor modulo 1009. So every component of $v'$ of holomorphic degree at least three vanishes. Conversely the resulting $v'$ is killed by $B$ and the seven ordinary directions preserving both $F$ and $\theta$. This proves equality in precisely the stated family.

## The zero sextic case

If $k_3=0$, the projection of the kernel to bivectors satisfies (1) with $T=r k_4$. The ordinary freedom has dimension at most eight. The projection is a $\mathrm{Spin}(7)$-submodule, so write its dimensions on $A,B$ as $7a,21b$. Each multiplicity space is a subspace of the three-dimensional space of binary quadratics. Any subspace of dimension at least two contains a square over $\mathbf C$. Every nonsquare line is equivalent to the mixed monomial under $\mathrm{SL}_2$. Applying this change to the equations is allowed even if it changes the unknown $T$.

The following tests in [response.py](response.py) use **rational elimination**. Subscripts indicate a fixed binary quadratic in the multiplicity factor. Here $c$ denotes just $\mathrm{diag}(1,-1,0,\ldots,0)\otimes j_2$ from $C$.

| Subspace imposed in (1) | Barred index mask | Nonzero right side at a zero row |
|---|---:|---:|
| $B_{u^2}$ | 29 | 32 |
| $B_{uv}+\langle c\rangle$ | 30 | 48 |
| $A_{u^2}+\langle c\rangle$ | 29 | $-80/3$ |
| $A_{u^2}+B_{uv}$ | 29 | $-160/3$ |
| $A_{uv}+C$ | 29 | 64 |
| $Z+C$ | 29 | −192 |
| $Z+B_{uv}$ | 30 | 48 |

Here $C$ in the table means its full 35-element basis. Fixing the four barred indices leaves only $\binom{16}4$ unknowns. For each output pair $i<j$, the coefficient row is $p\wedge e_i^*\wedge e_j^*$. The last column is the specified coefficient of the right side. Masks number bits from zero. The reported residual depends on row order, but inconsistency does not.

The first test gives $b\le1$. With $C$ present, rows two, three, five and six exclude every other block. Without $C$, if $b=1$ then row seven excludes $Z$. Row four excludes $a=3$ because the entire $A$ survives any change of binary coordinates. Thus at most $21+14=35$ remain. If both $C$ and $B$ are absent, the bound is $21+1$. Altogether the full rank is at least $496-8-35=453$.

For $v=r+F$, the eight ordinary directions and 35 pure bivectors give the reverse bound. For $v=F$ the three parts land in distinct degrees with ranks $85,248,120$, the last by a full modular minor. This proves both remaining assertions.
