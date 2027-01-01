# The first differential and a trace equation on at most 334 sheets

This is a classical construction for review. It combines the [first cylinder](CYLINDER.md), the [line differential](../pencil/FORMS.md) and the [theta argument](../readout/THETA.md). It gives a sufficient test on a candidate algebraic correspondence using only function fields and differentiation. Under the two cylinder calculations a solution exists. We have yet to exhibit the functions on the sheets.

## 1. A formula from one linear system

Let $C_1$ be the marked coefficient curve, $L=\overline{\mathbf Q}(C_1)$, and $B=u^2+\beta$. Use $Q$ for the coordinate of weight 12. Denote by $J$ the 25-by-25 coefficient matrix of
$$
 (P_A,P_C,P_Q)\longmapsto F_A P_A+F_C P_C+F_Q P_Q
$$
with degrees at most $7,3,12$ respectively, in the affine chart $g=1$. It is invertible over $L$ by the marked determinant. For the weight-23 numerator $M=B^2 C g^{16}$ solve
$$
 (P_A,P_C,P_Q)=J^{-1}[uM] .
$$
Here brackets denote coefficient vectors after substituting the parametrization. Primes denote derivatives in $u$ with the base fixed. Put
$$
 \boxed{\displaystyle
 \xi=\frac{P_A(0) C'(0)-P_C(0) A'(0)}{2 Q(0)}\,d\beta .}
$$
The formula specifies a generator of the holomorphic line $\Psi_1^t H^{2,1}(X_1)_a$, using **pullback** character $a$. We only need it up to a nonzero constant.

Indeed, on each general line use homogeneous parameters $[u:v]$ and lift $vM$ and $uM$ through the untwisted tangent-normal sequence using $J$. These are sections of the weighted Euler summands of degrees $7,2,3,12,1$, with the $B,g$ variations zero. Dividing the two lifts by $v,u$ gives local lifts of $M$ for the twisted sequence. Their difference represents the connecting class. On $v=1$ the first lift is regular and the second has principal part $(P_A,0,P_C,P_Q)/u$ at zero. Contract with the adjunction volume $dA\wedge dB\wedge dC/(2Q)$ up to a global sign. On the surface use the ordered tangent pair $\partial_\beta,\partial_u$. Since $B_\beta=1$ and $B_u(0)=0$, the coefficient of $du/u$ is exactly the displayed coefficient of $d\beta$, up to the common sign. Trace on $H^1(\mathbf P^1,K_{\mathbf P^1})$ extracts that residue. There are no other poles on the finite chart for the difference as a tangent cocycle. If $2Q$ vanishes elsewhere one uses another local expression for the regular adjunction volume.

For clarity, the trace from this computation to the cylinder has a constant factor. On the generic line, pass to the full root cover of [§3](CYLINDER.md#3-comparison-to-the-actual-fermat-classes). The Fermat class there is a fixed nonzero multiple of the pullback of the connecting class on the weighted hypersurface. The full root cover maps over the quotient torus onto the full inverse image in the cylinder with constant generic multiplicity. Indeed the monomial maps on projective tori are isogenies, and the induced map onto the fibre product is surjective here. To check the latter assertion, the exponents of the rotations on the $z$ coordinates from changing the roots are the rows of $m$ applied to arbitrary columns modulo 114, modulo common rotation. They lie in the character kernel. The four differences against the last row, restricted to the first four columns, have determinant of absolute value 114, so the image has index at most 114. The character has order 114, giving equality. The generic degree therefore counts each of the kernel rotations equally. On a general fibre all components contributing to the trace are obtained by taking closures and normalizations of these finite covers. Pullback followed by trace on canonical classes multiplies by the degree. Fibre integration commutes with restriction to the smooth part of the base and with this trace. This gives the claimed identification up to a nonzero constant independent of $\beta$. In particular the expression extends holomorphically on the normalization by its identification with the cylinder differential.

For the reduction of the coefficient at the mark, [differential.py](differential.py) gives $4\bmod 5$, $9\bmod 25$, and $9\bmod 125$ with the displayed sign. Replacing $M$ by the other 26 numerators gives the same ratios modulo 5 as the independent [twisted-gradient calculation](centres_review.md). See the [output](differential.txt). These computations fix a local generator, without a comparison to integral loops.

## 2. A sufficient algebraic trace identity

Use the [second curve and one-form test](../readout/README.md#2-one-explicit-differential-suffices-for-nonvanishing). Set
$$
 D(v)=-(2v+1)(v^2-2v-1),\quad P(v)=v^3+9v^2+6v+1,\quad
 H(v,q)=(1-3v^2+4v^3)D(v)^6 P(v)^{-8}q^{-97}.
$$
Use a finite product of finite extensions $E_i/L$ and moving points $(v_i,q_i)$ in the open of the second curve over $E_i$. Positive multiplicities may be represented by repetitions. A sufficient certificate is
$$
 \begin{split}
  &q_i^{114}=-v_i D(v_i)^8/P(v_i)^9,\qquad
    \sum_i [E_i:L]\le334,\\
  &\sum_i \mathop{\mathrm{Tr}}\nolimits_{E_i/L}
     \left(H(v_i,q_i)\frac{dv_i}{d\beta}\right)
        =h\,\frac{\xi}{d\beta},\qquad h\in\overline{\mathbf Q}^{\times}.
 \end{split}
$$
The equality must hold **in the function field**. Derivation extends uniquely in characteristic zero. Equivalently check that the ratio is nonzero and has zero derivative. Checking its value at just the marked point would be insufficient. Taking closures of the corresponding divisors, with pushforward multiplicities, gives a correspondence taking the second form to $h\xi$. Applying $\Psi_1$ gives a nonzero class since it is injective on the image of its transpose by the [nondegenerate multiplier](SCALAR.md). Thus the coupled packet is present. This test suffices for nonvanishing without evaluating a transcendental number. The scalar $h$ alone is not a Pham coordinate.

Conversely the [theta divisor](../readout/THETA.md) gives such data assuming the classical comparisons. It has degree 334 on the generic second curve over $L$. Discard constant points, including any outside the open. Its mixed component takes the second form to a nonzero multiple of $\xi$. Indeed the second form spans the image of the pullback $-b$ line under $\Psi_2^t$. Pairing with the mixed tensor forces the pullback $b$ label in the second factor and hence $a$ in the first. The pairing is nonzero since $\Psi_2\Psi_2^t$ is nonzero there and the pure tensor coefficient is nonzero. All forms and the divisor can be taken over $\overline{\mathbf Q}$, so proportionality is by an algebraic constant. The [degree estimate](../readout/BOUND.md) also bounds the opposite degree. Neither a small solution nor uniqueness of a divisor satisfying the test is asserted.
