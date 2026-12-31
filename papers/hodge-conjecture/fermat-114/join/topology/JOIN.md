# Signed Betti scalar of the Fermat join

Use the first-slot Pham marking on each factor and the target, with
$\epsilon=\exp(\pi i/d)$, $\zeta=\epsilon^2$, $d=114$. On the dimension-$n$ Fermat use
$$
 \delta_n=\prod_{i=1}^{n+1}(1-g_i)\Delta_n,\qquad
 \Delta_n=[\epsilon:y_1:\cdots:y_{n+1}],\quad
 y_i\ge0,\quad \sum y_i^d=1.
$$
The orientation is $dy_1\wedge\cdots\wedge dy_n$. The group acts by pushforward. Write $e_a=E_a\delta_3$, with $E_a$ the character projector using inverse character coefficients. For $A,B$ the Fermat threefolds in consecutively ordered slots, let $J$ take a homology cross product to its incident join with the complex orientation on the projective-line fibres and multiplicity one. The calculation below uses the geometric join pairing of the [TBI note](https://github.com/theblobinc/Witness-State-Theory/blob/8899a7b6276097d487eda85be5a8a9641e87622b/labs/wst-hodge-lab/docs/FERMAT114-EXPLICIT-JOIN-PAIRING-20261231.md) only at the last step.

**Result in concatenated order.** On a pair of nonzero primitive character lines,
$$
 \boxed{J(e_a\times e_b)=d E_{(a,b)}\delta_8,\qquad
 J^t(E_{(a,b)}\delta_8)=-e_a\times e_b.}
$$
Here the transpose in homology is adjoint to the middle intersection forms, with projection to $H_3(A)\otimes H_3(B)$. For the cohomology operation $T$ of that note this becomes
$$
 T(\mathrm{PD}(e_a)\boxtimes\mathrm{PD}(e_b))
   =-d\,\mathrm{PD}(E_{(a,b)}\delta_8).
$$
Indeed dualizing the oriented homological cross product contributes $(-1)^{3\cdot3}=-1$ against the external product of the two separate duals. The fibre has even real dimension, so pulling up the dual of the product contributes no further sign.

For $a=(1,25,43,57,102)$ and $b=(39,63,68,80,92)$, sorting the concatenation to $\beta=(1,25,39,43,57,63,68,80,92,102)$ is a permutation fixing slot zero with **seven inversions**. It takes $\delta_8$ to $-\delta_8$ by the simplex orientation. Thus in **sorted order** the homology scalar is $-114$ and the cohomology scalar just displayed becomes $+114$. Apply the same permutation, held fixed, to every unit multiple. A coefficient on a coupled homological tensor in the Pham basis is therefore multiplied by $-114$ when read back in that sorted marking.

## Local intersection at the first endpoint

We compute $\delta_8\cdot J(\xi\times\eta)$, ordering tangent vectors of the first cycle before those of the second. For the test it suffices to take compact middle cycles $\xi,\eta$ in the two affine Pham charts. Rotates of the Pham cycles have this property and span the character lines in question. Perturb them within those charts for transversality to the finite collections of rotated simplices, avoiding all their lower-dimensional faces by general position. This can be done on piecewise smooth chains by stratifying the faces, since all face dimensions are strictly below the middle dimension.

Use affine coordinates in the target $[\epsilon:u_1:\cdots:u_4:v_0:\cdots:v_4]$. The support of the Pham chain can meet the join only at $v=0$, since $F_B(v)=\sum v_j^d$ is a sum of nonnegative real numbers on every sheet. Near this endpoint identify the target with the product of the first affine threefold and a ball in $\mathbf C^5$ by
$$
 u_i=(1-F_B(v))^{1/d}\,u_i',\qquad\sum (u_i')^d=1
$$
using the root near 1. The join becomes $\xi$ times the cone
$$
 K(\eta)=\{(\epsilon z,z y_1,\ldots,z y_4): z\in\mathbf C,\ [\epsilon:y]\in\eta\}
$$
with the complex variable $z$ first, since its two real directions commute with the three directions of $\eta$. The Pham chain becomes
$$
 -\delta_3\times C,\qquad C=\prod_{j=0}^4(1-g_j)\mathbf R_{\ge0}^5
$$
where the $g_j$ in $C$ rotate the five $v$ slots. To check the minus sign on the positive sheet, the target orientation uses $(u_1,u_2,u_3,u_4,v_0,\ldots,v_3)$. Moving $u_4$ past the four displayed $v$ coordinates costs no sign, and $\partial u_4/\partial v_4<0$ at fixed $u_1,u_2,u_3,v_0,\dots,v_3$ in the interior. Replacing the first three variables by the normalized $u_i'$ has positive determinant at fixed $v$.

Grouping the tangent spaces for the intersection of the two products moves five directions past three, introducing a second minus. It remains to show
$$
 C\cdot K(\eta)=\delta_3\cdot\eta.
 \tag{1}
$$

## Perturbing the cone

Translate the first cone coordinate to $h+\epsilon z$, with $h$ small and $\arg h=\pi/(2d)$. Use the translation near the vertex, tapering to zero on a fixed outer annulus. This is a valid local perturbation because the original supports are disjoint on the compact annulus. The moved vertex is off $C$. All intersections computed below scale to the origin with $|h|$.

On a sheet of $C$ write $v_0=\theta r$ with $\theta=1$ or $\zeta$, $r>0$, and $v_j=\theta_j s_j$ for $1\le j\le4$, $\theta_j=1$ or $\zeta$, $s_j\ge0$. Then
$$
 z^d=\sum_{j=1}^4 s_j^d,\qquad z=\psi t,\quad
 \psi=\zeta^k,\quad t>0,\qquad \theta r=h+\epsilon\psi t .
$$
For fixed $k$ the remaining coordinates of the intersection are the intersections of $\eta$ with the simplex rotated by $\theta_j/\psi$ in its four nonconstant coordinates. Summing with the four difference signs gives $(g_0^k\delta_3)\cdot\eta$, since common rotation by $\psi^{-1}$ in these four slots is the first-slot rotation by $\psi$ in projective space.

To track the local orientation use holomorphic coordinates $(v_0,w,[\epsilon:y])$ with $w=(\sum_{j=1}^4 v_j^d)^{1/d}$ chosen to equal $z$ at the intersection and $y_j=v_j/w$. On $C$ the parameter order $(r,t,\text{simplex})$ has sign $-1$ relative to $(r,s_1,s_2,s_3,s_4)$, since moving $t$ to the front of the last four coordinates passes three directions. Moving the complex cone variable across the simplex costs no sign. In the first two complex coordinates the real determinant on the ordered columns
$$
 (\theta,0),\quad(0,\psi),\quad(\epsilon,1),\quad(i\epsilon,i)
$$
has sign $-\mathrm{sgn}\det_{\mathbf R}(\theta,\epsilon\psi)$ by the complex shear $(v_0,w)\mapsto(v_0-\epsilon w,w)$. The two minus signs cancel. Thus the multiplier before the first-ray difference sign is $\mathrm{sgn}\sin(\arg(\epsilon\psi)-\arg\theta)$.

For $\theta=1$ the positive solution $(r,t)$ exists precisely for $d/2\le k<d$, with determinant sign $-1$. For $\theta=\zeta$ it exists precisely for $1\le k<d/2$, with determinant sign $+1$ and first-ray coefficient $-1$. This follows by resolving $h=r\theta-t\epsilon\psi$ in the two directions. The result is
$$
 C\cdot K(\eta)=-\sum_{k=1}^{d-1}(g_0^k\delta_3)\cdot\eta
              =\delta_3\cdot\eta.
$$
For the last equality it suffices that $\eta$ is in a nontrivial first-slot character, since the full sum of rotations then pairs to zero. This proves (1) on the needed summands.

## Reading the adjoint

The resulting target intersection is
$$
 \delta_8\cdot J(\xi\times\eta)
 =(\delta_3\cdot\xi)(\delta_3\cdot\eta)
 =-(\delta_3\times\delta_3)\cdot(\xi\times\eta).
$$
The last sign is the ordinary product intersection sign. Project by testing against the opposite character on each factor. Equivariance gives the transpose formula in the box. To recover the forward scalar, the geometric self-intersection is $J^tJ=-d$ on the primitive tensor. Briefly, after blowing up both ends the ruling has normal degree $d-d-d=-d$. The exceptional restrictions of the lifted class vanish because they push one primitive factor into its ambient projective space. The self-intersection and projection formulas now give the stated adjoint identity. As the target character has dimension one, the two scalars determine one another, giving $+d$ in concatenated homology order.

[Finite sign check](check_angles.py) verifies the direction counts by integer arithmetic and the sorting parity. It does not check the local topology. The scalar is a comparison of Betti bases. It presupposes no selected algebraic cycle or prescribed source coefficient.
