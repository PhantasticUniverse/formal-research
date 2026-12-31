# Cubic correspondences for the degree-114 trace

The first possible degree over the $v$ plane is three by the [two-plane argument](../../surface/geometry/TRACE.md). Here is a necessary and sufficient system for that degree. It uses **three rational functions of two variables** and a first-order equation modulo a cubic. A solution reconstructs the surface directly and has a prescribed nonzero trace. The entire pure cubic case $b=0$ is excluded below, with no degree bound on the rational functions. The general system remains open.

Use the two-plane convention of that argument. Permute within the first block if needed to take $p=(1,13,43)$ and write $q$ for the opposite triple. The three possibilities in packet order are $(23,12,22),(42,11,4),(34,12,11)$. Write $k$ for the algebraically closed ground field $\mathbf C$, $B=k(v_1,v_2)$ and $v_0=1-v_1-v_2$. The Kummer equation reads
$$
 u^p=A W^{114},\qquad
 A=-\delta v^q,
 \qquad \delta=\kappa^{13},\kappa,\kappa
$$
respectively. The coordinate change within the first block of packet 0 also swaps the orientation of its plane. All traces below use the new order. The construction works over smaller coefficient fields if the data and the two trace constants are in that field and the cubic remains geometrically irreducible.

## Recipe

Choose nonzero constants $T_1,T_{11}$ and set
$$
 \ell=\lfloor 11q/114\rfloor,\qquad \tau=T_{11}/v^\ell,\qquad C=T_1/\tau.
$$
Choose $b,c,D\in B$ with $h=X^3-bX-c$ irreducible over $B$. Work modulo $h$, with $X$ the residue of the variable. Put
$$
 N=CX+D,\qquad H=A+X^3N^5+X^{12}N,\qquad h'=3X^2-b.
$$
Use $\Omega=dv_1\wedge dv_2/(v_0v_1v_2)$, $P=X\,db+dc$, $Q=X\,dC+dD$. Form the scalar $M$ by
$$
 M\Omega=(9N-4CX)\,d\log A\wedge P
          -4Xh'\,d\log A\wedge Q+57 P\wedge Q .
$$
Only derivatives in the rational function field $B$ are needed. Require
$$
 \boxed{\quad X M^2=\tau^2 H\pmod h,\qquad MH\ne0\pmod h .\quad}
 \tag{1}
$$
Then define
$$
 (u_0,u_1,u_2)=\frac{(A,X^{12}N,X^3 N^5)}{H},
 \qquad W=\frac{\tau X^2 N^2}{M}.
 \tag{2}
$$
The image in the two planes with this $W$ has degree three over the second plane and nonzero trace $T_1$. Closure of the full lift gives a surface cycle on the twisted fourfold as in the trace argument.

## Proof in both directions

Write $D_u=du_1\wedge du_2/(u_0u_1u_2)$, $J=D_u/\Omega$. Given a cubic hit, put
$$
 f_r=W^r u^{-\lfloor rp/114\rfloor}J,\qquad
 X=W^{-8}u_1u_2^3,\qquad Y=W^{-10}u_1u_2^4.
$$
The following table consists of identities of monomials.
$$
\begin{array}{c|rrrrrr}
 r&27&19&11&3&9&1\\\hline
 f_r/f_{19}& X^{-1}&1&X&X^2&Y&XY
\end{array}
$$
The two-plane trace proof gives
$$
 \mathrm{Tr}(f_1)=T_1\ne0,\quad \mathrm{Tr}(f_{11})=\tau\ne0,\quad
 \mathrm{Tr}(f_{27})=\mathrm{Tr}(f_{19})=\mathrm{Tr}(f_9)=\mathrm{Tr}(f_3)=0 .
$$
For clarity, in that proof the action of the rational correspondence between the two compact Fermat surfaces on a holomorphic form of character $rp$ is a nonzero scalar times $v^{\lfloor rq/114\rfloor}\mathrm{Tr}(f_r)$ times the target form of character $rq$ on the open chart. The factor multiplying the target form is constant when the corresponding holomorphic eigenspace exists. Otherwise the transfer vanishes. Nonvanishing at 1 implies nonvanishing at 11 by Galois covariance of the character projections of a **rational Betti** correspondence. For $9,19,27$ there is no target holomorphic form. For $3$ there is none except on packet 1, where multiplying the character by the unit $41$ gives $9$ modulo $114$, so the rational Betti map vanishes at 3 as well. This last step uses the one-dimensional source character at 9, which is holomorphic.

The two traces at 11 and 19 show $X\notin B$, so it generates the cubic field. The trace pairing with $f_{19}$ has kernel of dimension two, spanned by $1,X^{-1}$. Both $X^2$ and $Y$ lie in this span. Thus $X$ satisfies an irreducible depressed cubic as stated and $Y=C+D/X$ with the indicated $C$ by taking the trace of $f_1=f_{11}Y$. Moreover
$$
 f_{19}=\tau X/h'.
$$
Indeed the right side has the required pairings with $X^{-1},1,X$ by Lagrange interpolation, which gives $\mathrm{Tr}(R/h')=[X^2]R$ for $\deg R\le2$.

Now $XY=N$, $W^2=Xu_2/Y$ and $u_1/u_2=X^5/Y^4$. The Kummer equation gives $u_0/u_2=A/(X^8Y^5)$. Hence $u$ has the form (2) and $W^2=X^5N^4/H$. Using
$$
 D_u=d\log(u_0/u_2)\wedge d\log(u_1/u_2),\qquad
 dX=P/h',\qquad dN=C\,dX+Q
$$
gives $M=h'XN J$. Finally $WJ=f_1=Nf_{19}$ gives the formula for $W$ in (2) and the squared identity (1).

Conversely (1) and (2) give $W^2=X^5N^4/H$, so $u^p=A W^{114}$ by substitution. The same differential computation gives $J=M/(h'XN)\ne0$, and $X=W^{-8}u_1u_2^3$ recovers the cubic generator. The trace of $WJ=\tau X N/h'$ is $\tau C=T_1$ by interpolation. This proves sufficiency without choosing a square root.

## Exclusion of the pure cubic generator

Suppose $b=0$. Thus $X^3=c$ with $c$ an arbitrary rational function. Define $L$ by
$$
 L\Omega=9d\log A\wedge d\log X-4d\log A\wedge(d\log C+d\log X)
 +57d\log X\wedge(d\log C+d\log X).
$$
Here $d\log X=d\log c/3$, so $L$ belongs to $B$. Indeed
$$
 D_u=9d\log A\wedge d\log X-4d\log A\wedge d\log N
 +57d\log X\wedge d\log N.
$$
If $D=0$ then $M=3cCX L$, so $XM^2\in B$, whereas $H=A+c^2 C^5 X^2+c^4 C X\notin B$. Hence $D\ne0$.

Set
$$
 x=CX/D,\quad g=x^3=c C^3/D^3,\quad
 P_0=9c/(\tau^2 C D^2),\quad B_0=c^3/D^4,\quad E_0=A/(cD^5).
$$
There is a rational function $I$ such that $M=3cD(I+xL)$. Indeed $M=3cN J$ and
$N\,d\log N=D(d\log D+x(d\log C+d\log X))$.
Comparing $x,x^2,1$ in (1) after division by $\tau^2 cD^5$ gives
$$
 P_0 I^2=5+5g+B_0,\qquad
 2P_0 I L=10+g,\qquad
 P_0 g L^2=1+10g+B_0+E_0 .
 \tag{3}
$$
Irreducibility makes $g$ nonconstant and $1,x,x^2$ independent, so $L\ne0$. Put $l=L/T_1$, giving $P_0 L^2=9c C l^2/D^2$. By the last equation and the square of the middle equation, $D$ is a common root of
$$
 c(D^5+10c C^3D^2+c^3D)+A-9c^3C^4 l^2,\qquad
 36c C l^2(5D^4+5c C^3D+c^3)-(10D^3+c C^3)^2.
$$
Their resultant in $D$ must vanish. Regard its **55** monomials as $c^i C^j A^k l^r$ up to nonzero constants. Exactly one has $i=0$, namely a multiple of $A^6$.

Use homogeneous plane coordinates $[V_0:V_1:V_2]$ with $s=\sum V_i$, $v_i=V_i/s$. The four boundary lines are $V_0,V_1,V_2,s$ in that order. The divisor of $\Omega$ is the negative of the first three lines. The numerator defining $L$ has at worst simple poles on every prime divisor, since wedges of logarithmic differentials have this property at a generic point. Thus $\mathrm{ord} l\ge0$ at the first three lines and $\ge-1$ elsewhere.

Away from these lines $c$ cannot have positive order $m$. If $l$ is regular, the term $A^6$ would be uniquely lowest. If $l$ has a pole, the 55 orders are $im-r$. At $m=1$ there is a unique minimum $-3$, and at $m=2$ the unique minimum is 0 at $A^6$, which stays unique for larger $m$.

At a boundary line write $a=\mathrm{ord} A$, $t=\mathrm{ord} C$, and let $l_0$ be the lower bound above for $\mathrm{ord} l$. At least one term besides $A^6$ must have order at most $6a$. Consequently
$$
 \mathrm{ord} c\le
 \max_{i>0}\left\lfloor\frac{6a-jt-ka-r l_0}{i}\right\rfloor .
$$
For the three packets the four bounds are
$$
 (5,2,4,-12),\qquad(9,2,1,-12),\qquad(7,2,2,-12).
$$
The divisor of $c$ has total degree zero. This excludes the first and last packets. In the middle packet all bounds must be equalities and $c$ is a constant multiple of $v_0^9v_1^2v_2$. Then $l$ is affine linear, since wedges of coordinate logarithms divided by $\Omega$ are signed coordinates or zero. At $V_0$ it has order 0 or 1. In both cases with $\mathrm{ord}c=9$ the resultant has a unique term of least order, again impossible.

The [checker](check_cubic.py) verifies the algebra, resultant support and inequalities with exact arithmetic. Run it with Python 3.10 or newer and SymPy. The exclusion concerns the canonical generator $X=W^{-8}u_1u_2^3$. A cubic field that is cyclic can still have $b\ne0$ for this generator.
