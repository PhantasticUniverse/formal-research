# A restriction on moving points in the trace equation

Use the notation of [TRACE.md](TRACE.md), and put $k=\overline{\mathbf Q}$ and $Z=\xi/d\beta$. These tests concern the specific trace identity there.

## Remove all pure root extensions

For any one summand, if $q\notin L(v)$, its entire trace is zero. Indeed $L(v,q)/L(v)$ is Galois with a nontrivial subgroup of $\mu_{114}$ as deck group. The derivative of $v$ belongs to $L(v)$ and $q^{-97}$ has primitive character, so summing over the group kills the differential. A further extension only multiplies that zero by its degree. Constant points also contribute zero.

Thus one can require **without loss** that every remaining summand uses $E=L(v)$ with $q\in E$. Repeat according to the residual multiplicity. This preserves the certificate and never increases the sheet count. In polynomial terms choose a monic irreducible $m(V)\in L[V]$ and $r(V)$ of degree below $\deg m$ satisfying
$$
 m\mid P^9 r^{114}+V D^8.
$$
The derivative in the quotient is $-m^\partial/m_V$, where $\partial$ differentiates the coefficients with respect to $\beta$. Use ordinary multiplication-matrix trace in that quotient. An inexpensive necessary filter before finding $r$ is that the norm of $-vD^8/P^9$ be a 114th power in $L$.

## All single projected coordinates of rational degree at most twenty fail

Suppose all nonzero contributions use the same projected coordinate $v=a(\beta)/b(\beta)$ with coprime $a,b\in k[\beta]$ of degree at most $d$, allowing any root choices, multiplicities or further covers. Their differentials are constant multiples of a single one. If the trace test passes, taking 114th powers forces
$$
 Z^{114}=\mathrm{const}\cdot (v')^{114}
 \frac{G(v)^{114}}{v^{97} D(v)^{92} P(v)^{39}},
 \qquad G(v)=1-3v^2+4v^3.
$$
Here primes denote $\beta$ derivatives. In particular $v$ must be nonconstant. Write $W=a'b-ab'$ and use subscript $h$ for the degree-three homogenizations evaluated at $(a,b)$. The logarithmic derivative $Z'/Z$ must be a linear combination over constants of the logarithmic derivatives of
$$
 W,\ b,\ G_h,\ a,\ D_h,\ P_h .
$$
Its denominator has degree at most $(2d-2)+d+3d+d+3d+3d=13d-2$ and its numerator has strictly smaller degree. Since $Z$ is a unit at the marked point, after cancellation the denominator is nonzero there. The Taylor coefficients $s_j$ of $Z'/Z$ in $t=\beta+1$ therefore satisfy a constant coefficient recurrence of length at most $13d-2$ from that index onward. In particular the Hankel matrix $(s_{i+j})_{0\le i,j<259}$ is singular whenever $d\le20$.

Instead [points.py](points.py) gives determinant **1 modulo 5**. Both implicit systems for the line and the lift use the same invertible marked Jacobian, so their ordinary Taylor coefficients are integral at the chosen 5-adic mark. The denominators $2Q(0)$ and $Z$ are units there as well. Hence this determinant is nonzero in characteristic zero. No assumption about good reduction of a prospective rational function is required.

The script computes ordinary series in $t$ with coefficients in $\mathbf F_5[u]$ by convolution, packing $u$ coefficients into 32-bit slots. Each product before reduction has coefficients bounded by $530\cdot25\cdot16$ and $u$ degree at most 24. Fifth powers use Frobenius. The script checks the curve and lift equations through order 529 and takes the logarithmic derivative by series division. Run `python3 -B points.py` alongside `curve_jets.py` and `differential.py`, or pass their directory as the first argument.

This excludes in particular every Möbius substitution in $\beta$ for a single projected coordinate. It does not exclude sums over distinct coordinates, rational functions in the other line coefficients, or general correspondences.
