# A two-parameter family of rational curves for the first quotient

Xavier Butler · 31 December 2026 · Classical argument under review

The input is the affine model in §5 of [TBI's second-source note](https://github.com/theblobinc/Witness-State-Theory/blob/8899a7b6276097d487eda85be5a8a9641e87622b/labs/wst-hodge-lab/docs/CHATGPT-FERMAT114-EXPLICIT-ALPHA2-SOURCE-20261231.md). See also the lab's [earlier covering family](https://github.com/theblobinc/Witness-State-Theory/blob/8899a7b6276097d487eda85be5a8a9641e87622b/labs/wst-hodge-lab/docs/FERMAT_114_B_COVERING_FAMILY.md). We give equations for a surface $S$ and a dominant generically finite rational map
$$
 S\times\mathbf P^1\dashrightarrow Y_1
$$
onto the first threefold quotient. This supplies the missing ruled source in that note. It makes no assertion that $S$ is rational, or that $Y_1$ is birational to a product. The parameter surface is distinct from the desired surface in the Fermat **fourfold**.

## The model

Put $d=114$ and $X^3=\{\sum_{i=0}^4 z_i^d=0\}$. Take $Y_1=X^3/\ker\chi_{\alpha_1}$ for the projective diagonal action, where $\alpha_1=(1,25,43,57,102)$. On the open torus in characteristic zero use $x_i=(z_i/z_4)^d$ for $i<4$ and $w=\prod_{i<4}(z_i/z_4)^{\alpha_{1,i}}$. Here
$$
 1+\sum_{i<4}x_i=0,\qquad w^{114}=x_0 x_1^{25}x_2^{43}x_3^{57}.
$$
This cover has degree $114$ since the character has order $114$ and the diagonal action is free on the torus. TBI's affine torus equation and monomials are
$$
 F=A^3 C+A B C^5+A^2 B^5+Y^2+B C=0,
 \quad (x_0,x_1,x_2,x_3,w)=(A^3/B,AC^4,A^2 B^4/C,Y^2/(BC),ABY).
$$
The five exponent rows have a left inverse over the integers, given in the [independent check](geometry/check_alpha.py). Their primitive relation is the Kummer equation. This identifies the tori and the indicated hypersurfaces. We will use reduction modulo three **only for an auxiliary coefficient system**. The bad reduction of the Fermat variety plays no role.

## Compressing the degree

The weights of $(A,B,C,Y)$ are $(7,2,3,12)$. All terms have weight 24 on replacing $BC$ by $BCg^{19}$, where $g$ has weight one. Set $g=t^5$ and $T=t^{19}$. This makes $g^{19}=T^5$. Take polynomials $a,b,c,y$ in $T$ of degrees at most $7,2,3,12$ respectively. On their 28 coefficients impose the 25 equations $P_i=[T^i]P=0$, $0\le i\le24$, where
$$
 P=a^3c+abc^5+a^2b^5+y^2+T^5bc.
$$
At any solution the formula
$$
 (A,B,C,Y)=
 \left(t^{-35}a(t^{19}),t^{-10}b(t^{19}),t^{-15}c(t^{19}),t^{-60}y(t^{19})\right)
 \tag{1}
$$
gives $F=t^{-120}P(t^{19})$. This reduction lets us solve only 25 coefficient equations even though the original parameter appears to degree 456.

## A marked algebraic point

Add the three equations
$$
 a(1)=-1,\qquad c(1)=-1,\qquad y(1)=3 .
$$
Use the displayed order for the equations and the block order $a,b,c,y$ for the variables, constant term first. The following strings give one digit per coefficient.

| polynomial | coefficients modulo 3 |
|---|---|
| $a$ | `21220100` |
| $b$ | `212` |
| $c$ | `1211` |
| $y$ | `1101100200120` |

All 28 residuals vanish modulo 3. The augmented determinant is 1 modulo 3. One can check the upper block by multiplying variations of $a,b,c,y$ by
$$
 3a^2c+bc^5+2ab^5,\quad ac^5+5a^2b^4+T^5c,\quad
 a^3+5abc^4+T^5b,\quad 2y
$$
and summing. [One check](lead/verify_source.py) uses finite differences modulo 9. [Another](geometry/check_alpha.py) uses dual numbers and an integer determinant on the 25-dimensional kernel of the evaluations, with $(T-1)T^j$ for the three constrained blocks and $T^j$ for the free block. The restricted determinant also reduces to 1.

Write $R$ for the augmented residual and $J$ for its Jacobian modulo 3. Successive corrections $v\mapsto v+3^k s$ with $Js=-R(v)/3^k\bmod3$ lift the solution uniquely over $\mathbf Z_3$ by Hensel's lemma. The [finite replay](../logs/verify_source.log) through $3^{10}$ illustrates the recursion. Existence to all orders follows from invertibility. Over $\mathbf Q$ the locus with this Jacobian invertible is étale of finite type, so the lifted point factors through a finite extension of $\mathbf Q$. Choose an embedding of that field into $\mathbf C$. No transcendental choice of coefficients is needed. We have not determined the minimal field of this marked point.

At $T=1$ the equation becomes $b(1)^5+10=0$ with $b(1)\equiv2\bmod3$. Thus all four coordinates in (1) are nonzero at the mark in characteristic zero, including $Y=3$. In particular the entire curve is not confined to a boundary stratum.

## The two free parameters and the transverse direction

Retain only $c(1)=-1$ in addition to the 25 coefficient equations. Let $S$ be the irreducible component through the marked point after base change to $\mathbf C$. The same Jacobian minor calculation gives smoothness of dimension two there and local parameters $a(1),y(1)$. Equivalently one can take the open locus of this system where the augmented determinant, marked coordinates, $F_B$ and the following $C$ velocity are nonzero. This gives equations for a family without having to factor the component over a chosen field.

In the target $F_B=5b(1)^4$ at the mark, so $(A,C,Y)$ are local coordinates. At $t=1$ the surface maps with rank two into $C=-1$. The derivative in $t$ has four entries $19p'(1)-5m p(1)$ for the respective polynomial $p$ of weight $m$. These reduce to $(0,0,1,0)$ modulo 3. In particular $19c'(1)-15c(1)\ne0$ in the number field and hence in $\mathbf C$. This gives rank three. The target is irreducible as the quotient of the Fermat threefold. Dominance and generic finiteness follow by dimension.

[Passage to projective support](SUPPORT.md) combines this family with TBI's second family. What is still needed for an explicit cycle is a mixed divisor with controlled action after pushforward.
