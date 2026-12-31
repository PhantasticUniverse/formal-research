# A smooth simultaneous incidence and the converse on the open torus

Use the slots of [ENDPOINTS](ENDPOINTS.md) and write $w_j$ for raw coordinates. This calculation concerns the unprojected simultaneous join, with the raw [auxiliary equations](../AUXILIARIES.md). It gives a characteristic-zero three-dimensional branch dominating the curve pair and generically finite onto its fourfold image. It does not identify which component carries a given cohomological action.

## Restoring the raw phases

Work over an algebraically closed field of characteristic prime to 114. Fix the first raw cylinder value, the second line with parameters $v,q$ and a point on it in **powers**, and two appended points $[\epsilon:1]$, $\epsilon^{114}=-1$. Assume all powers are nonzero. In the notation
$$
 A=(X_0,Y,X_2,Z,X_4),\quad B=(U,V,W,X_3,R),\quad
 X_1=Y+U+V,\quad X_5=Z+W+R,
$$
the conditions
$$
 F=U^3-27YVX_1=0,\qquad G=R^2+4WX_5=0
$$
are sufficient to restore the raw incidence with these powers. The target phases here are free.

* In slots $(25,63,101,39)$ put $a=w_{25}^{38}$. Choose $b^3=V$, $c^3=-X_1$ with $abc=-U/3$, possible by $F=0$. Then $a^3+b^3+c^3=3abc$. Factoring the difference into three lines, replace $(b,c)$ by $(\omega b,\omega^{-1}c)$ for some $\omega^3=1$ to make $a+b+c=0$. Choose $w_{63}^{38}=b$, $w_{101}^{38}=c$, and $w_{39}^3=C_3w_{25}w_{63}w_{101}$ with $C_3^{38}=-3$. Then $w_{39}^{114}=U$.
* In slots $(11,68,92,57)$ set $c=w_{57}^{57}$. Take $a^2=-X_5$, $b^2=W$ with $2ab=R$, possible by $G=0$. Since $(a+b)^2=-c^2$, the common sign can enforce $a+b=ic$. Choose $w_{11}^{57}=a$, $w_{68}^{57}=b$, and $w_{92}^2=C_2w_{11}w_{68}$ with $C_2^{57}=2$. Then $w_{92}^{114}=R$.
* Set $w_{103}=w_{11}/\epsilon$, $w_{13}=\epsilon w_{101}$, and take $w_{80}^{114}=X_3$. The [second quotient](../pencil/lines/LINES.md) coordinate $q'=w_{39}^{-9}w_{63}^3w_{68}^{-4}w_{80}^2w_{92}^8$ has the prescribed 114th power. For $\rho=q/q'\in\mu_{114}$ multiply $(w_{63},w_{101},w_{13},w_{80})$ by $(\rho^3,\rho^{-3},\rho^{-3},\rho^{-4})$. Both auxiliaries and both points persist, and $q'$ gains $\rho^{9-8}=\rho$.

Thus passing to powers loses no points of this projected open incidence, even with the second curve parameter fixed. This claim leaves the target phases unspecified and gives no statement on the coordinate boundary.

## A nondegenerate mark modulo 5

On the [first marked chart](../centres/CYLINDER.md) write $B_f=u^2+\beta$ and use
$$
 A=(A_f^3C_f,A_f B_f C_f^5,A_f^2 B_f^5,Q_f^2,B_f C_f).
$$
On the second chart put $P=v^3+9v^2+6v+1$, $D=-(2v+1)(v^2-2v-1)$ and
$$
 B=t\big(P(s+v),-v(s+v)^3,v(s+3v+1)s^2,-v(s+3v+1)^2,-Ds\big).
$$
Indeed for $z=-P/D$, $x=-vD^8/P^9$, the second line has
$S=z^3s,\ T=z^4(s+v),\ R_*=-xz^6(s+3v+1)$.
Its five cubic terms $(T,xT^3,R_*S^2,R_*^2/x,S)$ are multiplied by $tP/z^4$.

At $(\beta,u,v,s,t)=(-1,0,1,3,3)$ modulo 5 we get
$$
 A=(4,4,1,4,2),\quad B=(4,3,4,3,1),\quad
 X=(4,1,1,3,2,4).
$$
Here $x=2$ avoids the singular cubic. The first coefficient Jacobian has determinant 4, and $\partial_\beta(A_f,B_f,C_f,Q_f)|_{u=0}=(2,1,4,0)$. The two equation gradients in the displayed parameter order are
$$
 dF=(0,0,2,2,0),\qquad dG=(0,4,2,2,2).
$$
The $(s,t)$ minor is 4. The determinant after appending $d(X_j/X_0)$ for $j=1,2,4$ is also 4. Thus the simultaneous incidence in the parameter charts is smooth of relative dimension three with local coordinates $(\beta,u,v)$. In particular it dominates the curve pair, since $q^{114}=x(v)$ is étale here. The target projection has rank three.

An explicit raw point uses $\eta$ of order $456$ in $\mathbf F_{5^{18}}$ with $\eta^{114}=2$. Put $(\epsilon,i,C_2,C_3)=(\eta^2,\eta^{114},\eta^2,\eta^3)$. The exponents of $\eta$ are

| Slots | Exponents |
|---|---|
| $1,25,43,57,102$ | $-138,6,0,2,1$ |
| $39,63,68,80,92$ | $6,3,6,3,4$ |
| $11,103,13,101$ | $0,-2,8,6$ |

The first row is the monomial image of 114th roots of $(A_f,B_f,C_f,Q_f)$ with exponents $(281,70,387,1)$. The second row gives $q=\eta^{-31}$. For other prescribed constants the phase argument above works unchanged.

For the lift, the power maps on the tori are étale. At the chosen point the first auxiliary triple of 38th powers is $(4,2,4)$, on exactly one of the three lines. The second triple of 57th powers is $(1,3,2)$, on exactly one of its two lines. Thus the raw branches persist uniquely locally after fixing the roots. More explicitly $F=U^3+27(abc)^3$ selects $U=-3abc$ among simple factors, and $G=R^2-4a^2b^2$ selects $R=2ab$ among simple factors with the respective triples. The corresponding monomial equations then follow by selecting the specified simple 38th or 57th root. The Fermat sums give the line equations by the same simple-factor argument. The auxiliary branches remain simple for other choices of constants, since $a^3\ne b^3$ on the first triple and $c\ne0$ on the second.

Fixing $\beta=-1,u=0,v=1$, Hensel lifting first the 25 coefficient equations and then $F,G$ in $s,t$ gives a characteristic-zero point on the marked component. All indicated minors remain units, and the raw phases lift as above over a finite extension. The solutions at fixed parameters are algebraic by the nonsingular square Jacobians. This proves the dimension and dominance claims over characteristic zero. A local branch of the right dimension alone does not prove a nonzero period or a global degree.

Run `python3 point.py` for [the exact check](point.py), including all 114 adjustments of $q$. See the [output](point.log).
