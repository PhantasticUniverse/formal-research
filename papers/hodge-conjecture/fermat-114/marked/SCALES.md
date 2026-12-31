# Fixing the eighteen Abel constants

**Classical calculation for review.** Use the marked component, the full torus correspondences and the [integral mixed tensor](../readout/THETA.md). For this choice the [Abel equations](../readout/ABEL.md) admit a specific algebraic right hand side. There are no individual scalars left to fit. We allow a single simultaneous sign, since either the Jacobian homomorphism or its negative gives the required nonzero trace. Matching one named oriented tensor without a sign change is a separate matter.

For the 18 unit indices $k$ with $A=[ka]_d$ of age two set $B=[kb]_d$, $C=d\mathbf1-B$, $j=[-17k]_d$, $d=114$. Here $a=(1,25,43,57,102)$ and $b=(39,63,68,80,92)$. The three ages are $2,3,2$. Write
$$
 G_A=\prod_i\Gamma(A_i/d),\qquad H_k=G_A G_B/(2\pi)^5,
 \qquad \chi_3(k)=\begin{cases}1&k\equiv1\bmod3,\\-1&k\equiv2\bmod3.\end{cases}
$$
Use the first differential $\xi_k$ from [the conormal formula](../centres/TRACE.md) and the second generator $\omega_j$ with the **signed primitive polynomial as printed** in [forms.csv](../pencil/forms.csv). One choice of right hand sides is
$$
 \boxed{\displaystyle h_k=\frac{6\chi_3(k)\sqrt3}{r_k H_k}.}
$$
The rational $r_k$ are computed below. [h.csv](h.csv) records $k,j,r_k,6\chi_3(k)/r_k$, followed by the exponents of **$H_k$**. The bases are the three indicated primes and $s_i=2\sin(\pi i/114)$. Every fractional power is the positive real root. For example the first coefficient is $684\sqrt3/H_1$. This formula uses no numerical integration or period recognition.

## 1. Residue convention and the first cylinder

Use the pole-two Fermat residue with numerator $z^{A-\mathbf1}$ and the ordered Euler volume. In the Jacobian cover its graded class in $H^1(\Omega^2)$ is the connecting class in [the first cylinder calculation](../centres/CYLINDER.md#2-two-line-computations), up to a convention factor shared with the second threefold. Indeed the local tangent-normal lift uses $\partial_i/F_i$ on $F_i\ne0$. Differences of lifts contracted into the adjunction volume give the two-index Čech representative with numerator the double contraction of the ambient volume and denominator $F_iF_j$. This is the pole-two instance of the [Carlson–Griffiths residue formula](https://www.mat.uc.cl/~roberto.villaflor/pdf2/res/PAMQ_14_03_A06.pdf#page=5). Each selected character occurs only in type $(2,1)$, so passage to the graded class loses no other component on that line.

The first volume factor is $-d^{-3}$ by the logarithmic calculation in [§3](../centres/CYLINDER.md#3-comparison-to-the-actual-fermat-classes). The full covering trace contributes $d^3$ by [the common cover comparison](../centres/TRACE.md). Hence $\Psi_1^t\eta_A$ is $\xi_k$ up to that convention factor and a fixed sign. We use the same order of pole, projective Euler convention and trace on the second family. The ratio of the two connecting-to-residue factors is one.

## 2. Second cylinder from the scaled cubic

Use TBI's cubic in [the scaled variables](../pencil/lines/LINES.md#1-the-quotient-and-the-cubic). Write $x=q^d=f(v)=-vD(v)^8/P(v)^9$. In order, the power coordinates are
$$
 TU^2,\quad xT^3,\quad RS^2,\quad R^2U/x,\quad SU^2.
$$
Write $F$ for their sum, $m$ for their five exponent rows in $R,S,T,U$, and $E=(0,1,0,-1,0)$ for the powers of $x$. For $h=(-9,3,-4,2,8)$ one has $h^t m=0,\ h\cdot E=1$. This fixes the branch $z^h=q$ for the Fermat lift. In the chart $U=1$ the four logarithmic rows for ratios against the last power coordinate, in $R,S,T,q$, have determinant $-114$. Taking $d$th roots therefore multiplies the logarithmic volume by $-d^{-3}$. The monomial factor for the word $C$ becomes $q^{C_1-C_3}$ times the coordinate product with exponents $C^t m/d$, indexing the five entries from zero. These are integers since $C$ is a multiple of $h$ modulo $d$. Passing to ordinary Euler volume in the projective coordinates leaves
$$
 M=(R,S,T,U)^{C^t m/d-\mathbf1}
$$
of degree two, and base factor $q^{C_1-C_3}\,dq/q$. No extra root multiplier occurs, since $z^C=(z^h)^u\prod_i(z_i^d)^{(C_i-uh_i)/d}$ whenever $C\equiv uh$.

The comparison extends over a general complete line. Pass to ordinary homogeneous variables $s_i$ by setting $(R,S,T,U)=(s_i^d)_i$, leaving $q$ fixed, and use $z_j=q^{E_j}s^{m_j}$. Both pulled-back defining equations are identical. On the torus the four-by-three difference matrix formed from the first three columns of $m$ has maximal minors of gcd one. Thus changing the four roots modulo common scaling realizes all $d^3$ kernel rotations, each once. No line in the working open meets the common base locus by the [incidence check](../pencil/cylinder/CYLINDER.md#2-the-curve-and-the-correspondence). Simultaneous vanishing of all logarithmic derivatives would force the five monomials into the kernel of the transpose of $[m\,|\,dE]$, which is invertible by the logarithmic determinant and the common degree three. Hence the inverse image hypersurface is smooth there. The comparison of connecting classes and the trace on the generic line follow as in [the first calculation](../centres/CYLINDER.md#3-comparison-to-the-actual-fermat-classes). The full degree $d^3$ cancels the absolute volume factor.

On the line put $U=1$, $z=-P/D$, $T=zS+z^4v$ and $R=-xz^3 S-xz^6(3v+1)$. Set $G=F_R=S^2+2R/x$ and $J=F_T=1+3xT^2$. Solve for two linear polynomials by
$$
 \Delta R\,G+\Delta T\,J=S M.
$$
The four columns $G,SG,J,SJ$ are invertible over $\mathbf Q(v)$. Equivalently the two homogeneous quadratics have no common zero, by smoothness along the line and the two tangent relations obtained by differentiating the linear parametrization. The connecting map uses lifts of $UM$ and $SM$, divided by $U,S$ on the two charts. On $U=1$ the latter gives the simple-pole term. Contraction of the adjunction volume against the variations and the two tangent directions gives the trace $\Delta R(0)/J(0)$ up to common sign. The base differential $dq/q$ already occupies the base direction. Thus no derivative of the line coefficients is needed in this contraction.

If $p_j$ is the polynomial in the second generator, the result divided by $\omega_j$ is
$$
 r_k=\frac{\Delta R(0)}{J(0)}
 \frac{x^{(C_1-C_3+j)/d} x'(v)}
 {d\,x(v)\,D^{\lfloor8j/d\rfloor}P^{\lfloor-9j/d\rfloor}p_j(v)}.
$$
Here $C_1,C_3$ are entries of the word. The exponent of $x$ is integral. [Exact elimination](scale.py) proves all 18 expressions constant in $v$, with values among $1/114,-1/114,1/57,-1/19$. A [second calculation](audit_scale.py) using sampled determinants agrees at $v=1,2,5$.

## 3. From the two cylinder scales to the Abel equations

Use the [Pham calculation](PHAM_H.md) with the [sorted join convention](../join/period/JOIN.md). The coefficient of the paired pushforward generators at $-k$ is $d\,\chi_3(k)i\sqrt3$. Contraction on the second factor contributes $-6d^3$ from the second cylinder followed by evaluation on $e_C$. On the first factor use the ordinary opposite-line intersection divided by the period on $e_A$. Writing $w_A=\prod_i(1-\zeta^{A_i})$ and $D_A=w_A G_A/(2\pi i d^4)$, we obtain up to a single sign
$$
 d\,\chi_3(k)i\sqrt3\,(6d^3)\frac{w_A D_C}{d^4D_A r_k}
 =\frac{6\chi_3(k)i\sqrt3}{r_k}\frac{w_C G_C}{G_A}.
$$
Reflection gives $w_C G_C/G_A=-i/H_k$, as required. The Gram factor uses the **first threefold** alone. No eigenvalue of the new cylinder on its image is assumed or inserted.

Finally [radicals.py](radicals.py) uses the reflection and multiplication formulas on $\log(\Gamma(t)/\sqrt{2\pi})$ for $t=1/d,\ldots,(d-1)/d$, exactly as in the [earlier audit](../audit/period/AUDIT.md). Rational elimination leaves no Gamma symbols for these 18 ten-term inputs. This proves the stated radical representations. The [Cartier calculation](CARTIER.md) supplies an independent necessary check on their relative signs. Neither the finite computations nor a comparison of predicted periods is a measurement on a separately constructed surface.
