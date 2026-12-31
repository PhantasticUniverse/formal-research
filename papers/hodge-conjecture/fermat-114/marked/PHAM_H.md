# Independent check of the 18 right sides

This checks the scalar conversion under the [theta](../readout/THETA.md), [first conormal](../centres/TRACE.md), second conormal and [marked period](../join/period/JOIN.md) comparisons. We leave one simultaneous sign free.

Write $A=[ka]$, $B=[kb]$, $C=d-B$ with residues in $1,\ldots,d-1$ and $d=114$. The ages are $2,3,2$. Define
$$
 w_A=\prod_i(1-\zeta^{A_i}),\quad G_A=\prod_i\Gamma(A_i/d),
 \qquad H=G_A G_B/(2\pi)^5 .
$$
Let $\eta_A$ be the pole-two Fermat residue and $D_A$ its period on $e_A$. With residue defined by tube integral divided by $2\pi i$, the link formula gives $D_A=w_A G_A/(2\pi i d^4)$ and likewise for $C$. A common sign in identifying the connecting map with this residue, or a simultaneous change of residue normalization, cancels in the ratio. In passing from a pole-two form to its graded residue there is no holomorphic three-form ambiguity for the given character since its age is two. The coefficient of the connecting class at pole order two is a unit up to sign, as follows by differentiating a local simple-pole lift, where $d(1/F)=-dF/F^2$.

A pushforward eigenvector $e_{-A}$ gives a Poincaré dual of pullback character $A$. Its coefficient relative to $\eta_A$ is obtained by evaluating on $e_A$, so it is $\pm w_A/(d^4D_A)$ by the dimension-three intersection form. Reversing the order only changes the common sign since $w_{-A}=-w_A$. For the second factor $\Psi_2\Psi_2^t$ contributes $-6d^3$ on $\eta_C$, and evaluation of that form against the dual of $e_C$ uses $D_C$. The surviving summand of the mixed class has pushforward index $-k$ on each factor. Its coefficient is
$$
 d(\zeta^{-76k}-\zeta^{-38k})=d\,\chi_3(k)i\sqrt3 .
$$
This includes the complete sum over 114 indices exactly once.

The two conormal computations identify the first and second transpose images with $\xi_k$ and $r_k\omega_{-17k}$ respectively up to the same comparison convention and fixed signs. In each, the projective log determinant $-d^{-3}$ cancels the full inverse image degree $d^3$. For the second determinant the four rows after dehomogenizing are $(0,-1,1,0),(0,-1,3,d),(1,1,0,0),(2,-1,0,-d)$ with determinant $-d$ before dividing by $d^4$. Projection along a complex line contributes the same comparison between algebraic and Betti trace on each side, so no residual $2\pi i$ occurs here.

Consequently the coefficient on $\omega_{-17k}$ is
$$
 \pm d\chi_3(k)i\sqrt3\,(6d^3)\frac{w_A}{d^4}
 \frac{D_C}{D_A}\frac{1}{r_k}
 =\pm \frac{6\chi_3(k)i\sqrt3}{r_k}\frac{w_C G_C}{G_A}
 =\pm \frac{6\chi_3(k)\sqrt3}{r_k H}.
$$
Indeed $w_C=(-2i)^5 e^{2\pi i}\prod_i\sin(\pi B_i/d)$ since the age of $C$ is two. Euler reflection gives $w_C G_C/G_A=-i/H$.

The two simultaneous choices correspond to the two Jacobian maps $f$ and $-f$. Both give a translated theta construction at the same nonspecial initial divisor using $W_0-f(x)$ and $W_0+f(x)$. Either suffices for a nonvanishing search. A signed identification with one prescribed mixed class would still need the common sign. Changing signs independently would not follow from this argument.

[Independent script](pham_h.py) uses the four-variable simplex calculation before reflection and the full Fourier sum, then compares with the gamma product and radical representation. In the CSV the rational coefficient is $(h/\sqrt3)H$ for the positive overall choice. The remaining exponents encode $H$ itself in the bases $2,3,19$ and $2\sin(\pi j/d)$. Thus divide by that radical. See [150-digit output](pham_h.txt). These numerical checks test the conversion, not the existence of a moving divisor.
