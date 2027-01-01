# Second derivatives of the cyclic Prym period map

Use the [marked period map](PRYM.md) $f$ from the twelve-dimensional deformation germ of the cyclic cover. Its central derivative has rank eleven. In the graph coordinates specified below the first and second derivatives together span sixteen dimensions. **This is a statement about derivatives.** The image still has dimension twelve. The construction of two branches sharing a bundle uses only the central first derivatives.

## Normalization of forms

Normalize the four points to $(a,b,-b,-a)$ with $ab(a^2-b^2)\ne0$. Indeed the Möbius involution exchanging first with fourth and second with third is conjugate to negation. Here $a,b$ are new coordinates. Put
$$
 P=(t^2-a^2)(t^2-b^2),\quad Y^2=P,\quad
 R_x=\prod_j(t-t_j)^{x_j/4},\quad \omega_x=dt/R_x.
$$
Take coherent radicals as in [the covering construction](PRYM.md).

In flat cohomology write the moving holomorphic space as the graph $u\mapsto u+Zu$ over the central holomorphic space $L$ with complement $\overline L$. For fixed $u,v\in L$, polarization pairs $d(Zu)$ with $v+Zv$ just as with $v$, by isotropy. The cotangent formula at every point therefore uses the product of the corresponding graph-normalized forms. A correction is normalized when its de Rham derivative has zero projection to $L$. When a product relation vanishes at the centre, its derivative is a well-defined quadratic differential. This removes dependence on trivializing the **source** cotangents.

Represent a deformation by a vector field $V$ on punctured discs over infinity, using their complement as the other chart. Corrections of a form $\omega$ on the two charts differ by $d(V\lrcorner\omega)$, fixing one common sign convention. In particular if the finite-chart correction is $d\phi$ with $\phi$ regular there and $\phi-V\lrcorner\omega$ regular near infinity, the derivative is a de Rham coboundary. Both vector fields below are invariant under $\sigma$ and so give deformations of the cyclic tower.

## Pairing with the kernel

The label 2222 in the target of the multiplication map consists of $(dt)^2p(t)/Y^3$ with $\deg p\le2$. The products span the even polynomials, namely $t^2-a^2$ and $t^2-b^2$. Thus $\xi=t^2Y\partial_t$ spans the kernel in the source. Serre pairing in this label is proportional to the residue at infinity of $t^2p(t)dt/P$. It detects $p=t$ and kills both even polynomials. All other labels pair to zero by character.

Take $\phi_x=(t^2-c_x^2)Y/R_x$ where $c_x$ is a branch point with exponent 3 in $x$. All such choices for one label have the same square. At finite points the orders $2-x_j$ of $Y/R_x$ become nonnegative after multiplication. Near infinity $\phi_x-\xi\lrcorner\omega_x=-c_x^2Y/R_x$ is regular. The corrections $d\phi_x$ are therefore flat, with
$$
 D_x=\frac{d\phi_x}{Y\omega_x}
 =2t+(t^2-c_x^2)\sum_j\frac{2-x_j}{4(t-t_j)}.
$$

For each row let $Q=\omega_x\otimes\omega_y-\omega_w\otimes\omega_v$. The exponent sums agree over the integers. The five relations form a basis of the conormal since their supports are disjoint. The table gives $(D_x+D_y-D_w-D_v)/(b^2-a^2)$, to be multiplied by $(b^2-a^2)Y\omega_x\omega_y$ for the derivative of the product relation.

| $x,y$ | $w,v$ | Output label | Factor |
|---|---|---|---|
| 2312,1223 | 3203,0332 | 1313 | $(a+b)/(2(t+b)(t-a))$ |
| 2312,3023 | 3203,2132 | 3113 | $b/(t^2-b^2)$ |
| 2330,1223 | 3221,0332 | 1331 | $a/(t^2-a^2)$ |
| 2330,3023 | 3221,2132 | 3131 | $(a+b)/(2(t-b)(t+a))$ |
| 2312,2132 | 3221,1223 | 2222 | $0$ |

The four nonzero outputs have distinct characters. Consequently the Hessian with one leg $\xi$, modulo the first derivative image, has rank four. In particular a maximal minor of $df$ has a nonzero first derivative. Indeed choose eleven independent columns and the kernel column, then vary along a direction whose mixed derivative with $\xi$ is normal and nonzero. This proves rank twelve arbitrarily nearby.

## The fifth conormal

For the last row take $S^2=(t-a)(t-b)$ and $\eta=t^2S\partial_t$, of label 2200. This time $\eta$ need not be in the kernel, so graph normalization matters.

* For $x=2312,3221$ the shifted labels $u=x-2200$ are 0112 and 1021. There is no holomorphic form of either label. Put $s=\sum u_j t_j/4$ and take $\alpha_x=(t-s)dt/R_u$. Since $R_u=R_x/S=t-s+O(t^{-1})$ on a chosen sheet at infinity, $\alpha_x-d(t^2/R_u)$ is regular there. The same calculation holds on all sheets up to constant character factors. The derivative has label $u$, hence zero holomorphic projection.
* For $x=2132,1223$ use $\alpha_x=d[(t+a)(t+b)S/R_x]$. The primitive is regular on the finite chart and subtracting $t^2 S/R_x$ leaves a regular function near infinity. These two derivatives are flat.

The ratios $\alpha_x/(S\omega_x)$ in the first case are $t+a/2,t+b/2$. In the second case they are
$$
 2t+a+b+(t+a)(t+b)\sum_j\frac{(2200)_j-x_j}{4(t-t_j)}.
$$
Substitution gives the derivative of the fifth product relation as
$$
 (b^2-a^2)t(dt)^2/(2SP).
$$
Pairing against $\eta$ gives a nonzero multiple of $\operatorname{Res}_\infty t^3 dt/P$. This detects the last conormal. The full second-order span depends on the graph chart.

[Exact replay](verify_prym.py) checks the five mixed formulas and the last diagonal formula by clearing the four linear denominators and interpolating on six values per variable. The resulting degrees in each variable are at most five.
