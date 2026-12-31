# Two curves supply all auxiliary divisors

The [first transfer](FERMAT_114.md) uses the divisor theorem for balanced four-letter words. Here are alternative transfers in which **all** auxiliary classes come from specified equations. This replaces the divisor choices in the small character transfers. The geometric work on the four-curve carrier is separate.

## 1. Two complete intersections

Use $X^2=\{\sum x_j^{114}=0\}\subset\mathbf P^3$. In each row set $f=h=0$, where $h=A-B$, $k=\sum_{j=0}^{n-1}A^{n-1-j}B^j$. The order of the four Jacobian rows is $(f,g,h,k)$.

* For type two take $n=57$, $C^{57}=2$, and $(u,v,w)=(x_0^{57},x_1^{57},x_3^{57})$. Put $f=u+v-iw$, $g=u+v+iw$, $A=x_2^2$, $B=Cx_0x_1$.
* For type three take $n=38$, $C^{38}=-3$, and $(u,v,w)=(x_0^{38},x_1^{38},x_2^{38})$. Put $f=u+v+w$, $g=u^2+v^2+w^2-uv-uw-vw$, $A=x_3^3$, $B=Cx_0x_1x_2$.

In each case $fg+hk=\sum x_j^{114}$. The equation $h$ is monic in the missing variable of $f$, so these are proper complete intersections, taken with their fundamental cycles. On the coordinate torus the derivative of $h$ in the missing variable is nonzero. The coordinate boundary meets each curve in a finite set, so they are generically reduced.

## 2. Exact projections

Use
$$
 B_2(a)=(a,a+57,-2a,57),\qquad
 B_3(a)=(a,a+38,a+76,-3a)
$$
modulo $d=114$. For word $b$ let $L_b$ be the coefficient of $x^{d\mathbf 1-b-\mathbf 1}$ in the Jacobian determinant. Equivalently multiply by $x^{b-\mathbf 1}$ and extract the socle coefficient in the Fermat Jacobian ring. [Villaflor Loyola, Theorem 1.2](https://arxiv.org/pdf/1812.03964#page=2) identifies nonvanishing with $L_b\ne0$. We only use nonvanishing and the product for opposite characters. See the [tube orientation check](SURFACE.md#orientation-check-for-the-determinant-test) for the dimension-dependent sign. The [intersection formula, Corollary 8.1](https://arxiv.org/pdf/1812.03964#page=18) gives $-L_bL_{-b}/d^5$ for the opposite projections. Indeed only complementary monomials multiply to the socle and the Hessian contributes $[d(d-1)]^4$. Projection is justified by linearity on diagonal translates. Equivalently project the primitive polynomial in Theorem 1.1 to its single character monomial.

| Word | $L_b$ | Opposite intersection |
|---|---:|---:|
| $B_3(37)$ | $493848 C$ | $-38$ |
| $B_2(3)$ | $-740772 i C^{54}$ | $-57$ |
| $B_3(13)$ | $493848 C^{25}$ | $-38$ |
| $B_3(34)$ | $493848 C^4$ | $-38$ |
| $B_2(51)$ | $-740772 i C^6$ | $-57$ |

The [exact checker](explicit_aux.py) expands both identities and all 180 socle tests. It evaluates the determinant of each monomial choice by the determinant of its exponent rows, shifting all four exponents down by one. The [output](logs/auxiliary.log) also checks the intersection constants at every unit translate. Thus in [the normalized inverse](audit/transfer/AUDIT.md) one may take the character projection of the indicated curve and divide the opposite projection by the displayed intersection. For a point pair take the corresponding projection of $[\epsilon:1]$, $\epsilon^{114}=-1$. The rotation acts regularly on the 114 points, so the opposite pairing is $1/114$ and the dual projection is multiplied by 114.

## 3. Moves

Begin at $W=(1,108,25,57,39,80,43,103)$ after the two common point deletions in [§3](FERMAT_114.md). Appending a word respects its displayed order. Delete the specified entries and retain the order of the others.

* For $103a_0$, append $B_3(37)$, remove $(1,113)$ and $(39,75)$, append $(54,60)$, remove $B_2(3)$.
* For $a_1$ and $a_2$, first append $B_3(13)$ and remove $(25,89)$ and $(39,75)$.
* For $a_1$ continue by appending $B_3(34)$ and removing $(34,80)$ and $B_2(51)$.
* For $a_2$ instead append $(12,102)$ and remove $B_2(51)$.

The terminal one-based slot orders are $(4,5,6,3,2,1)$, $(1,4,2,5,3,6)$ and $(1,5,3,2,6,4)$. These apply to this list of moves. The original third transfer has a different ordering. In both versions the longest intermediate word has 12 entries.
