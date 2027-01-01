# Scaled four corners and the equality case

Consider $r=16$, $(a_0,a_1)=(24,-8)$, $(b_0,b_1)=(4,12)$, with period two. On the two fourfolds take
$$
 \mathrm{ch}(A_i)=16+a_i\theta_X+W_i^X,\qquad
 \mathrm{ch}(B_i)=16+b_i\theta_Y+W_{\tau-i}^Y.
$$
The sum of $C_i=A_i\boxtimes B_i$ has exactly the proposed character $1024+512\Theta+2\,\mathrm{Re}(i^\tau\Omega_X\Omega_Y)$. Both signs are tested. See [phase conventions](GLUING.md) and [exact calculations](verify_scaled.py).

| Question | Conclusion |
|---|---|
| Full exponential Atiyah trace equations with freely assigned edge tensors | Solvable, including the high odd degrees |
| Euler characteristics on adjacent phases | Zero in both directions on both fourfolds |
| Slope-polystable realizations of all eight factors | Impossible. The coefficient 4 attains equality and violates a third-character identity |
| Actual [simple nonsplit rank-16 factors](NONSPLIT.md) | Constructed. Forward Hom dimensions 32 and 8, reverse degree-one dimensions at least 28 each |
| Full quadratic equation for those factors | No nonzero mixed solution. Their maps have severely restricted compositions |

The last result depends on the construction. The exponential trace calculation does not give a universal obstruction for other unstable nonsplit factors.

## What the full exponential tests say

Use the [connected trace convention](CONNECTED.md). Let $M_i$ be the odd-by-odd Künneth part of $\delta\,\mathrm{ch}(C_i)$ for a mixed period. These include the degree-three and degree-five legs. The calculation retains the entire exterior algebra, including zero higher rows. The sum of the four $M_i$ is zero. The edge equations arise by tracing $e^2$ against the full exponential of the Atiyah class. A return must supply the same tensor up to sign at both endpoints.

For even $i$ and odd $j$ put
$$
 F_{ij}=(M_i-M_j)/2+(M_1+M_3)/4 .
$$
The row sums are $M_i$ and the column sums are $-M_j$. With the sign of the return chosen accordingly, this solves all four trace equations as a **linear relaxation**. For each of the eight coordinate periods the four edge matrices have rank four. In the dense rank-four test they all have rank sixteen. More generally the connected rank argument still applies. The single and adjacent-subset ranks are $2d,4d$, where $d$ is the sum of the two mixed block ranks. In particular a single decomposable arrow each way on all edges is insufficient even for $d=1$.

An actual edge has to factor through two composition maps. For instance, on $X$ it uses
$$
 (f,\alpha)\longmapsto\mathrm{tr}(\exp T_X\,\alpha f),\qquad
 f\in\mathrm{Hom}(A_j,A_i),\quad
 \alpha\in\mathrm{Ext}^1(A_i,A_j).
$$
The two sides must use the coefficients of the same arrows. Free row and column balance says nothing about surjectivity of these maps or the off-diagonal equations. The [new construction](NONSPLIT.md) gives a concrete failure even with many maps.

## Euler characteristics and index conditions

The Todd class is one. For two characters $r+c_i\theta+W_i$ and $r+c_j\theta+W_j$, the top term of the dual product is just $W_iW_j$. Thus on each fourfold
$$
 \chi(E_i,E_j)=8\cos((i-j)\pi/2).
$$
The phase reversal on $Y$ leaves the cosine unchanged. In particular $\chi(A_1,A_0)=\chi(B_0,B_1)=\chi(B_1,B_0)=0$. The slope difference does not determine an index sign. For semistable bundles of unequal slopes, maps from higher to lower vanish. Serre duality controls the reverse degree-four group. The Euler identity alone still does not specify the degree-one group.

There is a stronger check on the proposed IT and WIT assumptions. Apply these to the **pairing bundle** $H=E_i^\vee\otimes E_j$ for adjacent phases. Individual indices of the factors would not suffice. For the normalized Poincaré transform $\Phi$ we have
$$
 \mathrm{rk}\,\Phi H=0,\qquad \mathrm{ch}_1(\Phi H)=0 .
$$
Indeed Riemann–Roch gives rank $\chi(H)$, and the term of degree two on the dual torus uses $\mathrm{ch}_3(H)$ times the square of the mixed Poincaré class. Here $\mathrm{ch}_3(H)=0$ since $\theta W_i=\theta W_j=0$.

* IT in any single degree would force all cohomology of every flat twist to vanish since the Euler characteristic is zero. This contradicts [Mukai inversion, Theorem 2.2](https://doi.org/10.1017/S002776300001922X).
* WIT in degree zero would give only the ordinary direct image, torsion free because the sheaf upstairs is locally free over the product. Rank zero then forces it to vanish, again impossible.
* WIT in degree one would give $\Phi H=Q[-1]$ for a torsion sheaf $Q$ with zero first character. It is supported in codimension at least two, since its divisorial cycle would otherwise be effective and have positive degree. But all derived fibres have no negative cohomology by proper base change. Thus $\mathrm{Tor}_j(Q,k(y))=0$ for $j>1$ at every point. A minimal free resolution has length at most one. Locally this nonzero torsion sheaf would have a square presentation by free modules of equal rank with injective left map. Its nonunit determinant would cut a divisor. This is impossible.

This last argument needs both vanishing characters. It does not equate WIT with fibrewise IT. No general vanishing of $\mathrm{Ext}^1$ follows here.

## Why the borderline factor cannot be polystable

The four squares $576,64,16,144$ all pass the [quadratic curvature inequality](CURVATURE.md). Its equality case is restrictive. Suppose $E$ is slope polystable with
$$
 \mathrm{ch}(E)=r+a\theta+W_k,\qquad a^2=r .
$$
Take a Hermitian–Einstein metric by the [Kobayashi–Hitchin correspondence](https://arxiv.org/pdf/1302.2846#page=12). In the notation of the curvature proof, the mean traces of the base matrices $H$ of the trace-free curvature vanish pointwise. The integrated inequality with $\zeta=i^k$ is an equality with positive sign. Every nonnegative defect in the sum must vanish. Thus in each Hermitian block matrix
$$
 H=\begin{pmatrix} A&C\\ C^*&B\end{pmatrix}
$$
both two-by-two diagonal blocks are traceless. The off-diagonal block satisfies $2\mathrm{Re}(\zeta\overline{\det C})=\|C\|_F^2$, so it has the form
$$
 C=\begin{pmatrix}p&q\\-\zeta\bar q&\zeta\bar p\end{pmatrix}.
$$
In particular $CC^*=C^*C$ is scalar. Now
$$
 \mathrm{tr}(H^3)=\mathrm{tr}(A^3+B^3)+3\mathrm{tr}(ACC^*+BC^*C)=0 .
$$
For a traceless Hermitian matrix this implies $\alpha^3\theta=0$ for the corresponding real two-form, by the third elementary symmetric function. The equality conditions define a real linear space. Polarization therefore kills **all** triple products in that space after multiplication by $\theta$. This handles noncommuting endomorphism coefficients as well.

By Chern–Weil the trace-free curvature represents the centered character. Consequently
$$
 0=\int [e^{-(a/r)\theta}\mathrm{ch}(E)]_3\,\theta
   =8a^3/r^2 .
$$
The last equality uses $\theta W_k=0$ and $\int\theta^4=24$. For $B_0,B_2$ the required value is **2**. The verifier checks the 220 polarized cubic coefficients of the ten-dimensional equality space at each phase and expands the centered character independently.

This excludes stable and polystable bundles for those two characters. It also excludes a semistable bundle with a filtration by locally free stable factors of the same slope, by taking their polystable direct sum. Approximate Hermitian–Einstein control alone need not control cubic curvature in a concentrating sequence. The proof does not rule out strictly semistable bundles with singular graded factors. Scaling strictly past equality would require another test.

## Replay

Run `sh replay.sh` and then `python3 -B check_connected_mutations.py` here. The latter tests all three baselines before changing any copies. This is an exact arithmetic replay with paper arguments for the geometry.
