# What strictness buys in the fourfold curvature test

For the [fourfold setup](CURVATURE.md) take the full character
$$
 H=r+a\theta+W_k,\qquad W_k=\mathrm{Re}(i^k\Omega).
$$
Here $a$ is a first Chern coefficient. The two tested lists, in order $a_0,a_1,b_0,b_1$, are

| $r$ | coefficients | smallest $a^2/r$ |
|---|---|---|
| 16 | $10,6,-24,40$ | $9/4$ |
| 283 | $30,18,-72,120$ | $324/283$ |

Both satisfy $a_0 b_0+a_1 b_1=0$ and $a_0+a_1=b_0+b_1$. The primitive coefficient stays one. The second list is used in the [four-axis bundles](AXES.md).

**Result.** For every phase and each of these coefficients the integrated Chern data through degree four are in the convex hull of pointwise Hermitian–Einstein data, including the square of the second character. More generally the construction below works for $r\ge4$ and $a^2/r>1$. Thus no pointwise inequality linear in these Chern–Weil forms with fixed test forms can separate the target after integration. In particular the [cubic equality argument](SCALED.md) does not persist. This leaves differential identities, global constraints and the existence of stable bundles open.

## Exactly what is matched

Use the flat metric and identify invariant forms with cohomology. Center the curvature by subtracting $(a/r)\theta\,1$. For a Hermitian–Einstein bundle with this first character the scalar part is the harmonic representative, since the determinant connection has constant contraction. At one point we allow **diagonal** centered curvature with real primitive $(1,1)$ entries $h_l$ summing to zero. These satisfy the algebraic trace and Einstein equations. Put $C_j=\sum_l h_l^j/j!$. A finite probability distribution on these arrays is required to give
$$
 \mathbb E C_j=[e^{-(a/r)\theta} H]_j,\quad
 \mathbb E(C_2^2)=(\mathbb E C_2)^2.
$$
The second equality is an extra test. Centered $C_1=0$ pointwise, so this also matches all products of character forms of total complex degree at most four after restoring the scalar part. Top coefficients use $\theta^4/24$. With $\rho=a^2/r$ the targets are
$$
 W_k-\rho\theta^2/2,\quad a^3\theta^3/(3r^2),\quad
 -3a^4/r^3,\quad 8+6\rho^2
$$
in order $C_2,C_3,C_4,C_2^2$. We used $\theta W_k=0$ and $\int W_k^2=8$.

## Construction

Write $D_i$ for the four coordinate divisors, in the order $z_0,z_1,w_0,w_1$. An array below is padded by zeros to rank $r$. All weights are probabilities. Set $L$ large. [The exact checker](verify_strict.py) uses $L=256$ for the two tables.

1. In the Hermitian block notation of the curvature calculation take zero diagonal blocks. For the upper right block take either $\mathrm{diag}(p,i^k\bar p)$ or the matrix with upper right $p$, lower left $-i^k\bar p$ and zeros on the diagonal, for $p=1,i$. For each corresponding form $h$ use the array $(2h,-2h)$ with weight $1/16$. Expanding the minors, their combined second form is $W_k-\sum_{i<2,\ j\ge2}D_iD_j$. The third vanishes and the two top numbers are $8,96$.
2. For each triple $i<j<l$ take $h=D_i+D_j-2D_l$ and $(zh,zh,-2zh)$ with $z=\mathrm{sign}(a)L$. The third character is $12z^3D_iD_jD_l$. Use weight $|a|^3/(6r^2 L^3)$ to match the required coefficient. This contributes neither top number.
3. Let $u,v$ be the remaining fourth character and remaining squared second character. Allocate fourth-character contributions $s_1=2u-v/12,\ s_2=v/12-u$. For $s_m\ne0$ take $m$ copies of the pair $(Lh,-Lh)$ **in one array**. The diagonal coefficients of $h$ are $(1,1,-1,-1)$ for positive $s_m$, $(1,1,1,-3)$ otherwise. Its determinant $d$ is $1$ or $-3$. The array contributes $2m d L^4$ to the fourth character and $12m$ times that number to the squared second character. Weight it by $s_m/(2m d L^4)$. Both top deficits are now zero.
4. The last two steps affect only diagonal products in $C_2$, by $O(1/L)$ and $O(1/L^2)$ for fixed $r,a$. The remaining coefficients in the $D_iD_j$ basis are strictly negative for sufficiently large $L$ since $\rho>1$. For each remaining coefficient $-b$ use the pair $\pm L(D_i-D_j)$ with weight $b/(2L^2)$. All higher contributions vanish. The total mass tends to $1/4$. Put the unused weight at the zero array.

The arrays are a local test of inequalities. No gluing of these values to a curvature field satisfying Bianchi or integrability is asserted. In particular this is no construction of a polystable bundle by averaging.
