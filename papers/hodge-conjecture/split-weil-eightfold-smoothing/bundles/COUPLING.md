# A primitive trace obstruction across complementary splittings

The two eight-dimensional period images in [EIGHT.md](EIGHT.md) and [CROSSED.md](CROSSED.md) concern different bundles on the same torus. For a direct sum the first-order image is the **intersection**, which here is zero. We test the more permissive ramified equation
$$
                 e^2+\mathrm{ob}_\xi=0
$$
with bundle change at order one and a polarized period change at order two. The mixed and block parts of $\xi$ may both be nonzero. Such a jet would not itself furnish a ninth simultaneous tangent direction.

**Main result.** A path through a bundle moving along a complementary disk cannot contribute to the primitive obstruction trace. This holds for arbitrary arrows between the two bundles, without a common external-product decomposition. It persists with a third pairwise complementary splitting. Internal arrows are a separate issue. We give a moving eight-corner realization in which the full quadratic equation fails for every nonzero period even with arbitrary internal arrows, while preserving the primitive class and allowing actual nonzero Hom and reverse degree-one maps.

| Test | Outcome |
|---|---|
| [Explicit matched signed lines](PAIR_CENSUS.md) | All Artin periods fixed, including iterated extensions of the lines |
| Arbitrary moving corners, using cross-splitting arrows and loops | No nonzero quadratic solution |
| Arbitrary moving corners with unrestricted internal arrows | Each splitting must supply its primitive obstruction internally |
| Moving realization by a quotient and a compensating line on each fourfold | No nonzero quadratic solution even with internal arrows |
| Three pairwise complementary disks | The same cross-splitting obstruction on every edge |

## 1. Naturality restricts whole traces

Let $V$ denote the sixteen-dimensional tangent space. For a bundle $E$ let $L_E\subset V$ be any space of first-order liftable directions. Use the unshifted normalized Atiyah class $T_E$ with $\mathrm{tr}\exp T_E=\mathrm{ch}(E)$. For $\eta\in V$ let $\delta_\eta$ replace a holomorphic generator by its period variation, annihilating antiholomorphic generators and acting by the product rule. The obstruction is $\delta_\eta T_E$ up to a common convention for sign and normalization. See [Huybrechts–Thomas, introduction theorem](https://arxiv.org/pdf/0805.3527#page=2).

For $x:E\to F[p]$, $y:F\to E[q]$, put
$$
             Z_E=\mathrm{tr}_E(\exp T_E\, y x).
$$
Here $p,q$ are Ext degrees. Coefficients of the exponential use exterior multiplication on forms. Trivialize cotangent bundles by translation on the torus. Then
$$
                 \delta_\eta Z_E=0\qquad(\eta\in L_E+L_F).
$$

Indeed, for $\eta\in L_E$ every term obtained by the product rule contains the zero class $\delta_\eta T_E$. The Ext entries contain no holomorphic differential indices to replace. For $\eta\in L_F$ first pass to $Z_F$ with the two entries exchanged. The full traces agree up to $(-1)^{pq}$ by Atiyah naturality and graded cyclicity in total form degree. To see naturality directly, represent an entry by a closed Dolbeault form. The commutator with the two curvatures is the Dolbeault differential of its covariant $(1,0)$ derivative by the graded Leibniz rule. Thus the even total Atiyah classes move across it in cohomology. No extension of either arrow along the base is required. Linearity gives the sum of the lift spaces.

In particular when $L_E+L_F=V$ every positive holomorphic degree of $Z_E$ is killed by **all** sixteen variations. This applies to a Hom and a reverse extension, or to two degree-one arrows. Nothing in the proof requires the arrows to factor through either splitting.

### The first positive holomorphic degree

For $s=p+q=1,2$, the joint kernel inside $H^{1,s+1}$ is exactly
$$
                         \Theta\wedge H^{0,s}.
$$
Write a form as $\sum_i u_i A_i$ with $u_i$ holomorphic and $v_i$ the matching normalized antiholomorphic basis. For $i$ of $z$ type and $j$ of $w$ type the condition is $v_j A_i+v_i A_j=0$. Modulo $v_i$, wedging $A_i$ with each of the four opposite generators gives zero. Since $s+1<4$, $A_i$ must be divisible by $v_i$. Write $A_i=v_i B_i$. For any fixed $s$-index support, the coefficients of $B_i$ agree along all opposite-type pairs disjoint from that support. Deleting at most two vertices from $K_{4,4}$ leaves a connected graph. This supplies one common $B$. Conversely $\delta_\eta\Theta=0$ on the polarized disk.

| Composition | Ambient dimension | Joint rank | Kernel |
|---|---:|---:|---:|
| Hom and reverse extension, $H^{1,2}$ | 224 | 216 | 8 |
| Two degree-one classes, $H^{1,3}$ | 448 | 420 | 28 |

Hence the degree-three trace may be nonzero, but it is polar. Its primitive part vanishes. A mixed quadratic return has the same restriction in degree four. This distinction matters because a Hom and a reverse extension alone have total Ext degree one, not two.

## 2. Detecting a proposed period

Take the unmodified moving corners of the two splittings. On either splitting their characters are
$$
   (r+mW_i^{(1)})(r+mW_{\tau-i}^{(2)}),\qquad m\ne0.
$$
Existence here uses the fourfold spread in [EIGHT.md](EIGHT.md), conditional on [Markman, Corollary 1.6.1](https://arxiv.org/pdf/2502.03415#page=9). For the same sign and common $m$, the sum of the two families has primitive term $4m^2T_\tau$. Taking positive multiplicities or twisting a family by $L^t$ preserves invariance of its total character since $\Theta T_\tau=0$.

Trace the diagonal equation at one vertex against $\exp T$. The obstruction contributes $\delta_\xi\mathrm{ch}$ by cyclicity. In holomorphic degree one apply a second variation and form
$$
   H_E(\xi):\eta\longmapsto \delta_\eta\delta_\xi\mathrm{ch}_2(E).
$$
Every return through a complementary vertex dies by Section 1. A loop square has zero exponential trace by the same graded cyclicity, also when taking the trace over a multiplicity space. A path with different endpoints cannot enter this diagonal equation.

For a block corner the kernel of $H_E$ is exactly $V_{\rm block}$. In the $z^X$ to $w^Y$ period block, replacing both $z^X$ generators of $\Omega_X$ gives the polarized determinant of that two-by-two period block times the four antiholomorphic $w$ generators. The $\Omega_Y$ term uses the other block. Varying the test entry $\eta$ within just one block recovers all four entries of $\xi$ there by nondegeneracy of the determinant polarization. Both coefficients are nonzero. Within-block entries die already on first variation by repeated indices. Interchanging the two $w$ halves gives kernel $V_{\rm mixed}$ at the crossed corner. Polar twists leave these Hessians unchanged since the initial first character is zero. The joint test has rank sixteen.

In particular a rank-one test is not answered by the scalar second derivative along that same direction. Its determinant can vanish. We pair with **independent test directions**. The verifier probes the rank-one matrix with entries $(z_0^X,w_0^X)$ and $(z_0^X,w_0^Y)$ both one and all others zero, and computes the full linear ranks as well.

For arbitrary first-order arrows write $e=e_{\rm int}+e_{\rm cross}$ according to the splittings. Every solution must satisfy at each original corner $E$
$$
 \delta_\eta\left[\mathrm{tr}_E\left(\exp T_E\,(e_{\rm int}^2)_{EE}\right)\right]^{1,3}
                   =-H_E(\xi)(\eta).
$$
Here the superscript selects the bidegree. This is a necessary equation on the internal arrows alone. If only loops and cross arrows are used, the two kernels force $\xi=0$. No choice of off-diagonal equations or higher terms repairs a failed diagonal equality. We do not infer that the internal arrows alone must solve the full system.

### Free exponential balance is a false positive

Let $M_i,N_j$ be the full character derivatives for the four vertices on either side, including multiplicities. Each side sums to zero. On the complete bipartite graph the freely assigned tensors $(M_i-N_j)/4$ have row sums $M_i$ and column sums $-N_j$. Thus signed balance holds in every exterior degree. Its failure as a geometric construction is now explicit. The needed row and column sums violate Section 1. [The checker](verify_coupling.py) includes equal weights, weights $(1,2)$, and weights $(2,3)$ with twists $(-1,1)$.

## 3. An eight-corner realization with unrestricted arrows

This step specifies the central bundles, since a cohomological character alone does not determine an Ext algebra. It is a choice within the moving fourfold construction. The lifts along the two individual eight-dimensional disks are retained.

Start on a single fourfold with moving $F_i$ of character $r+mW_i$, taking $r>4$ by padding. For sufficiently large $N$ take
$$
 0\to K_i\xrightarrow{s_i}F_i\to Q_i\to0,\qquad
 K_i=L^{-N}\otimes P_i,\qquad D=L^{-N}.
$$
Here $L$ denotes the fourfold polarization. Choose $P_i$ pairwise distinct and nontrivial flat twists. Replace $F_i$ by $Q_i\oplus D$. The compensating line restores its full character exactly. Flat twists and the sections extend locally on the fourfold disk by relative Picard smoothness and Serre vanishing. The construction works on each of the fourfolds in both splittings.

Choose $s_i$ nowhere zero and separating all $\mathrm{Hom}(F_i,F_j)$ simultaneously by evaluation. For each $j$ a finite collection of vectors at distinct points suffices to separate this finite-dimensional space. For large $N$ interpolate their values by sections of $F_i K_i^\vee$. The separating and nowhere-zero conditions are nonempty opens, as in [EIGHT.md](EIGHT.md). Then
$$
 \mathrm{Hom}(Q_i,Q_j)=0\ (i\ne j),\quad
 \mathrm{End}(Q_i)=\mathbb C,\quad
 \mathrm{Hom}(Q_i,D)=\mathrm{Ext}^1(Q_i,D)=0 .
$$
Indeed a map $Q_i\to Q_j$ precomposed with $F_i\to Q_i$ lifts uniquely to $F_i\to F_j$ by the degree-zero and degree-one vanishings against $K_j$. It maps $K_i$ into $K_j$. Their Hom is zero off the diagonal. On the diagonal subtract the corresponding scalar. Separation now forces the difference to vanish. The last two vanishings follow by applying $\mathrm{Hom}(-,D)$ to the presentation since $K_i^\vee D$ is nontrivial flat and $\mathrm{Ext}^{0,1}(F_i,D)=0$.

Use the modified factors on both sides of each corner. Inside each corner select the direct summand
$$
                         E_i=Q_i^{(1)}\boxtimes Q_{\tau-i}^{(2)} .
$$
Within this splitting no degree-one arrow leaves $E_i$ for a summand containing a $D$ factor, by Künneth and the last two vanishings. None goes to a different selected phase either, since both Hom factors vanish. Thus in the trace on $E_i$ only loops, copies of the same summand and returns through other splittings can contribute. All die under the Section 2 test. Common polar shifts per family do not alter the internal groups.

The coefficient of $W_i^{(1)}+W_{\tau-i}^{(2)}$ in $\mathrm{ch}_2(E_i)$ is $(r-1)m$. The extra terms are quadratic polynomials in the two fourfold polarizations. After two variations these terms cannot contribute to the four-antiholomorphic-$w$ coefficient. Each varied polarization contributes one $z$ and one $w$ index. This argument also covers a global polar shift. Thus the two selected tests again have joint rank sixteen. **There is no nonzero quadratic period for this realization**, with all arrows allowed. This includes any one-line simple quotient of the total sum satisfying the [Artin equivalence](EIGHT.md).

There are genuine nonzero cross maps here. With product principal lines in the two splittings the common $D\boxtimes D$ is the same eightfold line. The identity and a reverse scalar one-form $h$ have degree-three trace $-N\Theta h$, nonzero for $h\ne0$. Two scalar one-forms supply the polar degree-four traces. These examples span the permitted polar spaces. For an integral shift $t$ on a family take its fourfold sublines and compensating lines at exponent $-(N+t)$ before twisting the whole family by $L^t$. This keeps the common line and works simultaneously for any finite set of fixed shifts with $N$ large enough.

## 4. A third splitting

Rotate the two $z$ halves by $\frac15\left(\begin{smallmatrix}3&4\\-4&3\end{smallmatrix}\right)$ at each index, leaving the $w$ halves fixed. Clearing denominators on the whole torus gives an isogeny scaling $\Theta$ by 25 and $T_\tau$ by $5^8$. Pull back the block family. Its disk has columns over $w^X$ in the $(3,4)$ graph of the $z$ halves and columns over $w^Y$ in the $(-4,3)$ graph. These are the inverse images of the original block columns. The pullback moves there because the isogeny intertwines the corresponding complex structures, also for the local period graphs.

Any two of the three spaces span $V$. Thus every cross return is still polar at the first positive holomorphic degree. The three individual Hessian ranks are eight and each two together give sixteen. In particular adding this third family cannot remove the obstruction at the selected vertices of Section 3. This does not cover arbitrary triples with noncomplementary pairs.

## Scope and replay

For unrestricted moving representatives an escape would need internal arrows supplying the missing primitive terms, a change of central object before the period moves, or a different pattern of lift spaces. For a pair with smaller sum of lift spaces, the exact restriction is the joint kernel over that sum. A failure at order two does not by itself exclude a first nonzero period term of higher order.

Run `sh replay.sh` and `python3 -B check_connected_mutations.py` in this directory. The arithmetic covers exterior ranks, full free balances, isogeny normalization, correction characters and the independent [line-pair census](PAIR_CENSUS.md). The proofs of naturality and existence are mathematical arguments, without Lean verification.
