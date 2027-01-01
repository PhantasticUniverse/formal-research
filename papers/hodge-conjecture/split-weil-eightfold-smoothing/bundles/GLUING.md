# Four products, eight bridges and a hub

The phase sum works in cohomology. The shared-factor extensions can even make a **simple bundle of rank 1153**. They do not give the requested transverse motion.

| Setting | Conclusion on the 16-dimensional polarized Weil disk |
|---|---|
| Split sum of four corners | All eight off-block directions are obstructed. The other eight lift if the fourfold factors lift jointly over their respective four-dimensional disks. |
| Split thirteen-vertex sum with arbitrary first-order classes on the sixteen edges | The [quadratic obstruction](YONEDA.md) persists even with extra Hom components when the hub factors have zero shifted Atiyah class. |
| Thirteen vertices with integrable pure shared-factor arrows and projectively flat hub factors | The same eight directions are obstructed at the glued bundle, including when both orientations are allowed. See [the partial Atiyah test](YONEDA.md). |
| Any iterated extension of products from simple, mutually Hom-orthogonal lists on each side | All mixed period coordinates vanish over every Artin base. This allows arbitrary extension entries and repetitions. See [the filtered proof](YONEDA.md). |
| Explicit simple bundle below | The image of the period tangent map is zero. The period is fixed even on Artin lifts. |

For the fixed unit normalization this is an upper bound. [A separate existence argument](EIGHT.md) attains eight for an unspecified positive multiple, making the bundle simple by a further polar correction. In particular, [Markman's fourfold algebraicity statement](https://arxiv.org/pdf/2502.03415#page=9) derives algebraicity via degeneration. It does not supply the particular simultaneously deforming bundles assumed by this test.

## The character and the consistency checks

Take $X=Y=E_i^4$ with two $(z,w)$ slots on each, the [diagonal action](README.md), and product polarization $\Theta=\theta_X+\theta_Y$. On either fourfold set

$$
\Omega=dz_0\,dz_1\,d\bar w_0\,d\bar w_1,\quad
W_k=\mathrm{Re}(i^k\Omega),\quad k\in\mathbb Z/4.
$$

Products of forms denote wedge products. On the eightfold $R_8+iI_8=\Omega_X\Omega_Y$. Write $A_k$ for the first factor and $B_k$ for the second, with respective characters $r e^{a\theta_X}+W_k^X$ and $r e^{a\theta_Y}+W_{\tau-k}^Y$. The partner shift is $\tau=0$ or $1$. Write $A_*,B_*$ for hub factors of ranks $u,v$ with pure exponential characters at the same slope $a$.

The vertices are
$C_k=A_k\boxtimes B_k$, $L_k=A_k\boxtimes B_*$,
$D_k=A_*\boxtimes B_k$, and $H=A_*\boxtimes B_*$.
For the corners alone the character is

$$
4r^2 e^{a\Theta}+2\,\mathrm{Re}(i^\tau\Omega_X\Omega_Y).
$$

Indeed $\sum W_k=0$ and $\sum i^{2k}=0$. The two like-conjugation terms in the product survive and the two opposite ones cancel. Adding the bridges and hub replaces $4r^2$ by $4r^2+4r(u+v)+uv$. This identity holds in every degree and survives extensions. The partner for $\tau=1$ has **negative** imaginary sign. Both characters are invariant on the Weil disk. Multiplication by the fourfold polarization kills each $W_k$, and $\int W_kW_l=8\cos((k-l)\pi/2)$. The exponential terms in the Euler pairings cancel by duality and primitivity. On the eightfold the only nonzero entries are the corner pairs with indices of the same parity, each 64. In particular $\chi(F,F)=512$. The two [integral diagonal slice differences](README.md) are 36864 and $-10752$.

Two restrictions on realization matter here.

* The trial $r=4$, $a=3/2$ would give $\chi(A_k)=4(3/2)^4=81/4$ on the principally polarized fourfold, impossible by Riemann–Roch.
* No factor with this pure primitive correction is slope semistable for the given polarization. For rational $a$, pull back by a multiplication map clearing the slope and twist to zero first Chern class. Finite étale pullback preserves semistability here, since the maximal destabilizing subsheaf would descend. The second character pairs to zero with the complementary polarization power, yet is nonzero. This contradicts [Simpson's flat filtration criterion as stated by Langer, Theorem 1.3](https://www.numdam.org/article/AIF_2011__61_5_2077_0.pdf#page=9). For the total bundle even the normalized second character vanishes, while the fourth character is nonzero. The same argument excludes semistability there. Simplicity is a different requirement.

## Actual rank-16 factors at the central point

We give the construction at $a=0$, with $u=v=1$ and both hub factors trivial. Line names in one slot denote pullbacks of the degree-one origin line under the indicated elliptic quotients

$$
x=z,\qquad y=w,\qquad p=z+w,\qquad i=z+iw,\qquad m=z-w.
$$

The symbol $i$ in a line name stands for the fourth quotient. A minus sign takes the inverse line. A pair takes the external product in the two slots. Use the following numbered lists, starting at zero in each row.

| List | Pairs |
|---|---|
| $S$ | $(-x,p),(-y,p),(p,-x),(p,-y),(-i,i),(i,-m)$ |
| $P$ | $(x,i),(y,i),(p,p),(i,x),(i,y),(i,m)$ |
| $N$ | $(-3p,0),(-3i,0),(0,-3p),(0,-3i)$ |

Here $0$ means the trivial line and $-3$ is an inverse third power. For phase $k$, precompose the first slot with $z\mapsto i^k z$. The sum of all sixteen characters is $16+W_k$. For example, writing $d_f$ for the divisor of a slot quotient, the complex slot form is $(d_i-d_x-d_y)-i(d_p-d_x-d_y)$. The negative of the product of the two slot forms is $\Omega$. Expansion of the line characters $1+nd_f$ gives the table, including cancellation of every divisor. The last source and last positive line have opposite cross terms and help connect the extension.

### Flat choices and cohomology

Make all the following choices jointly and generically for the four phases on each factor.

1. Twist each $P$ and each $S$ other than $S_1$ by an independent flat line on the fourfold.
2. For $S_1=(-y,p)$ twist by a general flat line pulled back from its two displayed quotients. Choose distinct twists in different phases. The underlying two quotient maps here are unchanged by rotation.
3. Match $N_0,N_1,N_2,N_3$ to $S_2,S_5,S_0,S_4$, respectively. Use the parent's flat twist times an independent flat line pulled back through the two quotients of that parent.

Here is the Ext calculation. On a slot, two independent Gaussian quotient maps give an isogeny to $E_i^2$ of degree the norm of the Gaussian determinant (that is, $|\det|^2$). Thus for a full-rank difference of two words, the index is the number of negative powers among the four signed powers of the difference. The dimension in that index is the isogeny degree times the absolute product of the powers. This follows from elliptic Riemann–Roch, Künneth and the projection formula for the finite isogeny. All flat twists pull back through the isogeny. A general flat twist on a degenerate difference kills cohomology by restriction to the connected kernel.

For all differences requiring a general twist there is a free full flat parameter, except for the following cases. Between two $S_1$ lines the ratio is a nontrivial flat line. Relative to the trivial line, $S_1$ has degrees $(-1,1)$ on the two quotient curves and two unused elliptic directions. Thus both directions have zero Hom and one-dimensional $\mathrm{Ext}^1$. A matched difference from $S$ to $N$ has degrees $(-4,1)$ up to order on its two quotients, with trivial flat restriction on their common kernel. It has zero Hom in both directions and four-dimensional $\mathrm{Ext}^1$ in each direction. The two quotient maps here are on separate slots and each is primitive, so the quotient splits. All other twists can be chosen at once by avoiding finitely many proper closed conditions.

### Two successive connected extensions

The sixteen lines are pairwise Hom-orthogonal. Between distinct phases all line-to-line degree-one groups vanish except from $S$ to $P$. Within one phase the only additional off-diagonal degree-one groups are the matched pairs just discussed. [The index verifier](verify_gluing.py) checks every full-rank difference, including the signs of its Euler characteristic by a separate exterior product.

First form
$$
0\longrightarrow \bigoplus(P\cup N)\longrightarrow A_k
\longrightarrow\bigoplus S\longrightarrow0
$$
using a nonzero component on every available source-to-target edge. There are twenty edges to $P$ and four to $N$. The graph is connected. For pairwise Hom-orthogonal simple constituents, every endomorphism preserves the subbundle, is scalar on each constituent and must give equal scalars at the two ends of each nonzero extension component. There is no extra map back from the quotient to the subbundle. This proves simplicity. Different phases and the trivial line are still mutually Hom-orthogonal by the filtrations.

For $k\ne l$ the two long exact sequences identify $\mathrm{Ext}^1(A_k,A_l)$ with $\mathrm{Ext}^1(\bigoplus S_k,\bigoplus P_l)$. Indeed the other degree-one groups vanish and the degree-zero cross terms vanish. In particular the dimensions for $l-k=1,2,3$ are **64, 76, 56**. Since the sink lines $P,N$ have no cohomology in either direction against the trivial line, the two degree-one groups against that line each have dimension one. Repeat on $Y$ with the prescribed phase permutation.

Second, on the product form
$$
0\longrightarrow \bigoplus_k(L_k\oplus D_k)\longrightarrow F
\longrightarrow H\oplus\bigoplus_k C_k\longrightarrow0.
$$
Take nonzero classes on all sixteen arrows from the quotient to the subbundle. Each chosen space has dimension one by Künneth. Connectivity and simplicity apply again. We obtain a locally free **simple rank-1153** bundle. There are 56 directed nonzero degree-one spaces between distinct vertices of the split thirteen-term sum, with total dimension 1600, including the transitions between bridges. The sixteen arrows used here form a bipartite orientation so there are no composable pairs in the extension matrix.

## Why this realization has an even smaller period locus

Each $P$ line has zero outgoing $\mathrm{Ext}^1$ to every other line in all phases and to the trivial line. In particular a product $M=P_a^X\boxtimes P_b^Y$ in one corner has zero outgoing Hom and $\mathrm{Ext}^1$ to every other graded line of the resulting filtration, by Künneth. The line occurs once. The extension of $M$ by the lower layers at its filtration step therefore splits, giving a subbundle $M$ of $F$. Then $\mathrm{Ext}^1(M,F/M)=0$.

Consequently every Artin lift of $F$ carries a lift of the inclusion as a subbundle. Across a small extension the differences of local lifted subbundles give a Čech cocycle in $\mathrm{Hom}(M,F/M)$ tensored with the small kernel, which can be killed by the degree-one vanishing. Apply this to each chosen $M$ separately. In particular their first Chern classes stay of type $(1,1)$.

Holding the opposite factor fixed, $P_0-P_1$ and $P_3-P_4$ in divisor notation give $d_x-d_y$ on the two respective slots. Using both factors gives all four slot differences. The Weil period graph is symmetric with only $z$–$w$ entries. Restriction of a central $(1,1)$ form to its antiholomorphic graph is exactly linear in these entries. Each difference kills the entries through its slot, with the within-slot coefficient doubled. The joint rank is 16. Thus **this particular simple realization has constant period**, even allowing the lifts to forget all presentations.

## Scope and replay

Run `sh replay.sh` in this directory with Python 3.10+ and assertions enabled. The programs verify the indicated exterior algebra, indices, connectivity, ranks and support counts. Bundle existence and deformation theory are mathematical arguments. The use of a finite sample to check complex exponentials, or of Euler pairings to guess degree-one dimensions, would not establish these conclusions.

The open case is a construction outside the [two obstruction hypotheses](YONEDA.md) with actual motion of its factors. In particular allowing arbitrary Hom components between distinct factors in a non-product gluing would change the problem. No proof of algebraicity on the general eightfold follows.
