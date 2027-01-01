# Explicit coupling of the two matchings

The [signed construction](CROSSED.md) has a direct counterpart on the original splitting. Their combined line lists force the period to stay fixed over every local Artin base. This holds after arbitrary iterated extensions of the listed lines and after independent polar shifts of the two families. A second census uses the literal sixteen [original lines](GLUING.md) on each block fourfold. Those have a different normalization and different motion.

## Matching the primitive terms

Use $X=(z^X,w^X),Y=(z^Y,w^Y)$ and $X'=(z^X,w^Y),Y'=(z^Y,w^X)$. In each fourfold use the two slots $(z_j,w_j)$, $j=0,1$. Let $D_{j,t}$ be the divisor from $z_j+t w_j$ as in the signed construction. The signed phase $k$ consists of the sixteen lines
$$
 \epsilon_0D_{0,t_0}+\epsilon_1D_{1,t_1},
 \qquad t_j\in\mu_4,\quad\epsilon_j=\pm1,\qquad
 t_0t_1=\epsilon_0\epsilon_1 i^{-k}.
$$
Each line may have its own flat twist. The sum of the characters is $16+8W_k$ by the two-slot sign and root-of-unity sums. Pair phases $k,\tau-k$ on either splitting for $\tau=0,1$. This partitions the signed 1024-line list into four corners of rank 256 on each splitting. Each list has total character $1024+128T_\tau$ with $T_\tau=\mathrm{Re}(i^\tau\Omega_X\Omega_Y)$. The matched sum has $2048+256T_\tau$. A polar twist multiplies the corresponding rank term by the polar exponential and leaves $T_\tau$ unchanged.

The old sixteen lines have character $16+W_k$. Their four corners contribute $1024+2T_\tau$. In particular the literal old list does not have the four moving directions of the signed block list. We use its **split** version for comparison. These calculations concern columns of line bundles, before taking any final eightfold quotient.

## Exact dimensions on the central eightfold

Let $B$ be one block corner and $C$ a signed crossed corner. Twist $C$ relative to $B$ by $L^t$, with $c_1(L)=\Theta$. In the table all twists in $\mathrm{Pic}^0$ are general, independently at the fourfold line level. A generic choice kills cohomology on every degenerate difference by restriction to its connected kernel. The ratio for any fixed pair varies through the whole dual eightfold, and there are finitely many pairs. The count is the same for every one of the sixteen corner pairs and both values of $\tau$ at each listed shift. Singular counts refer to the 65536 ordered line pairs in a **single** pair of corners.

| Block input | $t$ | $\dim\mathrm{Hom}(B,C)$ | $\dim\mathrm{Ext}^1(B,C)$ | $\dim\mathrm{Hom}(C,B)$ | $\dim\mathrm{Ext}^1(C,B)$ | Singular |
|---|---:|---:|---:|---:|---:|---:|
| Signed | 0 | 1536 | 4096 | 1536 | 4096 | 24576 |
| Signed | 1 | 566016 | 1012992 | 0 | 0 | 0 |
| Signed | 2 | 25912832 | 10362880 | 0 | 0 | 12736 |
| Original | 0 | 0 | 0 | 1024 | 6016 | 39680 |
| Original | 1 | 513216 | 853816 | 0 | 0 | 9728 |
| Original | 2 | 23677056 | 7849856 | 0 | 0 | 19472 |

[The census](verify_pairs.py) decomposes each difference into two Hermitian four-by-four matrices, one for each slot number. In order $z^X,z^Y,w^X,w^Y$ the off-diagonal two-by-two block has the form
$$
 \begin{pmatrix}-a&c\\ d&-b\end{pmatrix},
$$
where $a,b$ come from the block presentation and $c,d$ from the crossed one. The program expands the principal minors including the squared modulus of this determinant, then translates the characteristic polynomial by the polar shift. Since all roots are real, sign changes in the nonzero coefficients of $\det(xI+H)$ count negative eigenvalues exactly. The index of the last nonzero elementary symmetric function gives the rank. For signed slots at zero shift we also check the determinant against the squared change-of-basis determinant times the product of the four signs. In full rank the inertia must be that of these signs by congruence.

In full eightfold rank the unique cohomology degree is the negative index and the dimension there is the absolute determinant, by elliptic diagonalization up to isogeny and Riemann–Roch as in [NONSPLIT.md](NONSPLIT.md). Reverse dimensions follow by Serre duality. A separate alternating-sum check uses
$$
 \chi(B,C)=256^2 t^8+32m_B^2\,8^2,\qquad m_B=8\text{ or }1.
$$
Indeed nonpolar terms can pair only when both fourfold determinant factors from each side occur. A missing factor leaves an uncoupled coordinate pair that a power of $\Theta$ cannot fill. In the surviving terms the two conjugate choices each give $16m_B^2\,8^2$ in the normalized exterior basis. Both corners have the same $\tau$.

## Why even special twists do not supply the return

Each slot-number matrix has rank at least two for every scalar shift. For the original input if $a$ or $b$ is zero then the off block has determinant $-cd\ne0$. Otherwise a Hermitian rank-one matrix cannot have zero entry between the two $z$ coordinates and nonzero incident entries at both. Thus each full difference has rank at least four.

For a difference of rank $s$, the first possible cohomological degrees in the two directions sum to at least $s$. This follows by diagonalization, including the null coordinates. So a Hom and a reverse degree-one class cannot use the same two lines. Even two opposing degree-one arrows cannot do so. A trace on a line sum uses exactly such returns to the same summand. Consequently all the cross traces vanish on these corners, including the degree-three trace of a Hom and a reverse extension. The large unshifted dimensions use different line pairs. No assumption about tensor ranks or the off-diagonal equations enters this obstruction.

For the old block lines, the positive product lines of [the original diagram](GLUING.md) have no outgoing degree one to other block lines for general twists. Their period tests have rank sixteen already on corner zero, as in the line-persistence calculation there. One may also see this using the five common positive words in positions 0 through 4 of the positive list. Their differences give the two coordinate differences in the two slots. On both fourfolds the corresponding diagonal divisor tests already force all sixteen entries to vanish. Since cross returns are zero on each line, the literal comparison also has no nonzero quadratic solution.

## All orders for the matched signed families

Give the two signed families arbitrary **constant per family** polar shifts. Choose the higher family, breaking ties at will. In it fix an all-positive line $P$. For every other listed line $Q$ with different first class,
$$
                    \mathrm{Ext}^{0,1}(P,Q)=0.
$$
Here and below this notation denotes vanishing in both degrees. To see it for the same matching, a change of slot phase contributes at least one negative eigenvalue to $Q-P$. A change of sign at a fixed phase does too. If only one slot changes, the sign-product constraint forces a negative sign and the opposite phase there, giving two negative eigenvalues. For the other matching, restrict the difference to the kernel of its four quotient covectors. The original positive sum restricts to rank at least two. Indeed in each slot-number group the two two-dimensional row spaces of the two matchings intersect in dimension at most one. They cannot coincide since a coordinate pair in one graph projects onto separate pairs in the other and both coefficients are nonzero. The relative polar shift can only make this restriction more negative. These bounds hold for all flat twists.

Collect all copies with the first class of $P$. In any filtration by the listed lines they can be moved to the subbundle end. Swapping past a different line uses the splitting of the corresponding two-step subquotient by the degree-one vanishing. For this subbundle $S$ of the filtered bundle $F$, $\mathrm{Ext}^1(S,F/S)=0$ follows by the two filtrations. The obstruction to lifting the subbundle in a lift of $F$ lies in this group tensored with the small kernel. Thus $\det S$ lifts across every Artin extension. Its class is a positive multiple of the chosen class, so the same linear period condition holds in characteristic zero.

Apply the dual argument to the all-negative lines of the lower family as quotients. Negating four signs preserves the product constraint. The global polar summands have no effect on the period tests. The two lists of 64 classes each have constraint rank twelve, with kernels the four entries of their respective matchings. The combined rank is **sixteen**, checked in [verify_coupling.py](verify_coupling.py). The graph equations are linear on the polarized disk, so the period is fixed even over nonreduced Artin bases. This covers arbitrary positive repetitions and either order of shifts for the two signed families at common $\tau$. The [one-line quotient equivalence](EIGHT.md) carries this conclusion to the corresponding sufficiently negative line quotient. It does not assert all-order rigidity for arbitrary moving fourfold factors.
