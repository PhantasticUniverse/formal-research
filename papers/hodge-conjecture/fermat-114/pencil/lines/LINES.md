# An explicit curve of 27 lines for the second Fermat quotient

Use the second character $\alpha_2=(39,63,68,80,92)$, $d=114$ and $A=13\alpha_2=(51,21,86,14,56)$ modulo $d$. This is the five-term cubic of [TBI's second source](https://github.com/theblobinc/Witness-State-Theory/blob/8899a7b6276097d487eda85be5a8a9641e87622b/labs/wst-hodge-lab/docs/CHATGPT-FERMAT114-EXPLICIT-ALPHA2-SOURCE-20261231.md), here studied over one parameter. All curve degrees and genera refer to the smooth projective normalizations over $\mathbf C$.

**Result.** The quotient is birational to a cubic surface fibration over $q$. Its generic 27 lines are parametrized by the connected degree-27 cover
$$
 C:\quad q^{114}=-\frac{v D(v)^8}{P(v)^9},\qquad
 P=v^3+9v^2+6v+1,\qquad D=-(2v+1)(v^2-2v-1).
$$
The curve $C$ has genus 334. The formulas below give a family from $C\times\mathbf P^1$ to the quotient and a conic pencil on the pulled-back generic cubic. This is a candidate source for a correspondence. Its image is a surface. No assertion about the Gysin map of this surface or an exceptional fourfold period is required for the calculation.

## 1. The quotient and the cubic

Let $X_i$ be the projective power coordinates with $\sum X_i=0$. On the torus the quotient has the additional coordinate
$$
 W^{114}=\prod_{i=0}^3(X_i/X_4)^{A_i}.
$$
Indeed the monomial with these exponents on the original Fermat coordinates generates the cyclic quotient since $A$ has order 114. Put
$$
 h=(-9,3,-4,2,8),\qquad x=X^h,\qquad q^{114}=x.
$$
Since $7h\equiv A\pmod{114}$, one may choose $q$ uniquely by $q^7=W X_4^2/(X_0 X_2)$. Explicitly, raise this last ratio to power 49 and divide by $x^3$, using $7\cdot49-3\cdot114=1$.

Start with $tu^2+ct^3+rs^2+r^2u+su^2=0$. Set $R=cr$, $S=s/c$, $T=t/c$ and $x=c^3$. Dividing by $c$ gives
$$
 Tu^2+xT^3+RS^2+R^2u/x+Su^2=0.\tag{1}
$$
Thus $c=q^{38}$ works. The five summands give the $X_i$ in order, and $W=q^7 RT/u^2$ by direct multiplication.

Conversely set $u=1$. Given projective representatives $X_i$, form
$$
 \ell=\frac{X_2^2 X_0^3}{X_4^4 X_1 X_3},\qquad
 T=\ell X_0,\quad S=\ell X_4,\quad R=\frac{X_2}{\ell X_4^2}.
$$
Then the terms of (1) are precisely $\ell X_i$. Substitution from (1) gives $\ell=1$ when $u=1$ and those five terms are used as representatives. This proves birationality over the parameter $q$ on the open torus.

## 2. Recovering every line

For $c\ne0$ the cubic is smooth except at $c^3=-2^{18}/3^{15}$. At $u=0$ vanishing of the derivatives in the original coordinates would force $t=s=r=0$. At $u=1$ the derivatives force $r=-s^2/2$, $s^3=1$, $3ct^2=-1$, and then the equation gives $t=-9s/8$, $c=-64/(243s^2)$.

The plane $u=0$ cuts an irreducible cuspidal cubic $xT^3+RS^2=0$. A line through its cusp $[1:0:0:0]$ would lie in the tangent plane $u=0$, which contains no line. Every line therefore meets the plane where $S\ne0$ and has the unique expression
$$
 T=zS+au,\qquad R=-xz^3 S+bu .
$$
Equating the coefficients of $S^2u,Su^2,u^3$ in (1) gives
$$
 b+3xz^2a+xz^6=0,\quad
 z+1+3xz a^2-2z^3 b=0,\quad a+xa^3+b^2/x=0 .
$$
The middle equation excludes $z=0$. Put $v=a/z^4$, $Q=3v^2+6v+2$. Eliminating $b$ leaves
$$
 z+1+xz^9 Q=0,\qquad v+xz^8 P=0 .
$$
Since $P(0)=1$, these imply $vP\ne0$. Elimination now gives $z(P-vQ)=-P$, with $P-vQ=D$. The result is
$$
 x=f(v)=-vD^8/P^9,\qquad
 z=-P/D,\qquad a=z^4v,\qquad b=-xz^6(3v+1).
$$
Each root of $f(v)=x$ for generic $x$ therefore gives a line, and $v=a/z^4$ recovers its label. Since $f$ has degree 27, this directly counts all 27 lines.

## 3. Branches and degrees

The map $f$ has the following branch partitions.

| Value of $x$ | Ramification indices |
|---|---|
| $0$ | $8,8,8,2,1$ |
| $\infty$ | $9,9,9$ |
| $-2^{18}/3^{15}$ | six 2s and fifteen 1s |

Indeed $f'=-D^7 H/P^{10}$ with
$$
 H=4v^6-156v^5-291v^4-256v^3-102v^2-12v+1.
$$
The polynomial $-3^{15}vD^8+2^{18}P^9$ is $H^2$ times a degree-15 polynomial $L$. The product $vPDHL$ is squarefree. These give every critical point, and the total ramification is $22+24+6=52$.

For $m=3,114$, take $y^m=f(v)$, with $y=c,q$ respectively. The function $f$ has a simple zero at $v=0$, so this extension of $\mathbf C(v)$ has degree $m$ by Eisenstein. Thus the cover over $y$ is connected of degree $27$ by the tower law. In particular a field extension of degree divisible by 27 is required to select a line on either generic cubic, and this degree suffices. The divisor orders of $f$ on the $v$ line are
$$
 (1,8,8,8,2,-9,-9,-9),
$$
where the order 2 is at $v=\infty$. Each order $n$ contributes $m-\gcd(m,n)$ to the ramification of the cyclic map to $v$. Riemann–Hurwitz gives genera 3 and 334 respectively.

For the map $C\to\mathbf P^1_q$, an index $e$ over 0 or $\infty$ in the table splits into $\gcd(e,114)$ points of index $e/\gcd(e,114)$, by local normalization of $z^e=q^{114}$. Thus the partition over 0 is six 4s and three 1s, over infinity nine 3s. Each of the 114 roots of $q^{114}=-2^{18}/3^{15}$ has the last partition in the table. The total ramification $18+18+114\cdot6=720$ gives genus 334 independently.

## 4. Surface and conic pencil

Substitute the displayed line into (1) with $[S:u]\in\mathbf P^1$. Together with $W=q^7 RT/u^2$ this defines a rational map from $C\times\mathbf P^1$ to the finite quotient. A general line meets the torus since none of $S,u,T,R$ vanishes identically. The map is birational onto its surface image. Indeed the quotient recovers $q$ and the point on (1), and any two distinct lines on a smooth fibre intersect in at most one point. The union of these intersections is finite over the generic base point, so a general image point recovers its line and $[S:u]$.

For a conic pencil over $\mathbf C(C)$ write $R_0=-xz^3S+bu$, $T_0=zS+au$ and substitute
$$
 R=R_0+w,\qquad T=T_0+kw.
$$
For fixed $k$ this parametrizes a plane through the selected line. Removing its factor $w$ gives the residual conic
$$
 S^2+2R_0u/x+k(u^2+3xT_0^2)
 +w(u/x+3xk^2T_0)+xk^3w^2=0.
$$
The pencil has a smooth generic member. A reducible or double conic would use another line or a repeated copy of the chosen line. Each other coplanar line determines one plane, and the line can occur with multiplicity at least two only in its tangent plane at a fixed general point. This leaves finitely many exceptional parameters. No section of the conic pencil is assumed.

Run `python3 -IB check_lines.py` with SymPy. The [verifier](check_lines.py) checks the line elimination, critical polynomial identities, genus arithmetic and monomial inverses. The geometric uses of normalization and incidence are arguments by hand.

## 5. Geometric monodromy

The line cover has full $W(E_6)$ monodromy over each of the three parameters $x,c,q$. Here is a short finite verification of the group step. The geometric input is the [classical line configuration on a smooth cubic](https://math.stanford.edu/~vakil/02-245/sclass15B.pdf#page=1). In a blow-up marking take the six exceptional lines $E_i$, the fifteen $H-E_i-E_j$ and the six $2H-\sum_{j\ne i} E_j$, where $H$ denotes a plane pullback. The pairing in these coordinates has matrix $\mathrm{diag}(1,-1,\ldots,-1)$. Monodromy along the smooth family preserves this pairing by transport of line classes. In particular the three local permutations of $f$ have product one in a common incidence group, with the types in §3. Indeed away from the three branch values the formulas identify the sheets of $f$ with the lines of (1) over $x$.

Run `python3 -IB check_monodromy.py`. The [standard-library calculation](check_monodromy.py) constructs the permutations induced by the six root reflections in $E_i-E_{i+1}$ and $H-E_1-E_2-E_3$. These generate a group of order 51,840. This is the full incidence group since there are just 72 unordered sets of six skew lines, and the pairings with any fixed ordered exceptional basis distinguish all lines. Thus an automorphism is determined by the ordered images of those six lines, giving the upper bound $72\cdot6!$.

The 36 elements of type $2^6 1^{15}$ form one conjugacy class containing the six generators. Fix one such reflection $t$. There are 1,440 possibilities for an element $g$ of type $(1,2,8,8,8)$ with $gt$ of type $(9,9,9)$. They form one orbit under the centralizer of $t$. The verifier generates the full group from one such pair, hence from every such pair. This proves the assertion over $x$ without numerical continuation or a choice of paths.

Over either power base change, restrict to the punctured base, where the change is a connected cyclic cover. Its fundamental group maps to a normal subgroup of the original monodromy. It contains a conjugate of $t$ since the change is unramified at the finite nonzero branch value. The normal closure of $t$ contains all six generators. Thus the group is unchanged.
