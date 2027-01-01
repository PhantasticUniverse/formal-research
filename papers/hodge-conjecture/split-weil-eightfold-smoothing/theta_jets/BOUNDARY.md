# What survives beyond the quadratic graph calculation?

This continues the [degree-five construction](README.md). The tests concern the stated central sections and the prescribed first graph displacement. The fixed jet means the **specific** output of `verify_escape.test()`, including the choices of free coefficients made by rational elimination. A vanishing central restriction does not impose a scheme structure or multiplicity.

| Test | Computation | Consequence within this construction |
|---|---|---|
| Twisted 4, first order | Restriction rank 0 at both marks | The sixfolds remain |
| Degree 5, first order | 73 at both marks, 67 preserving the coordinate tori | Four-dimensional reduced base locus on a sixfold, including extra components |
| Degree 5, through second order with fixed graph motion | Restriction rank 1 at both marks | Five-dimensional reduced base locus on a sixfold |
| 280 filtered odd swaps | Compatible subspace of dimension 3 | All its hybrid gradients vanish |
| Fixed first section corrections, arbitrary second corrections | A rational left functional pairs to 1 with the cubic target for $B_{01}B_{02}B_{03}$ | This first choice cannot extend through order three |

Run `python3 -B verify_slices.py`, `python3 -B verify_hybrid.py` and `python3 -B verify_cubic.py`. The scripts use exact rational operations, plus finite-field witnesses for nonzero minors. The geometric interpretations and hypotheses are below.

## 1. Restriction of the full graph lift

Fix slot $q$ at $(T,T)$ with $T=0$ or $h$. Call the other three slots $i,j,k$. On a pair put $V=H^0(E^2,L_5\boxtimes L_5)$, of dimension 25, and use the section

$$K(z,w)=s_5(z)s_5(w)(x(z)^2-x(w)^2).$$

The full first-order graph lift restricts to exactly

$$
 K_iK_j V_k + K_iK_k V_j + K_jK_k V_i.
$$

[Verification](verify_slices.py) goes through every character block with a possible equal-character pair. The restriction evaluates the unique nonzero basis section on each side at the mark, expands permutations of the remaining slots, and computes exact ranks. The displayed products span a subspace of the measured rank $1+3(25-1)=73$. The code checks containment by elimination and directly checks first liftability of each product extended by the two nonzero factors at $q$.

Each $K$ vanishes on the four graphs of one pair. Its divisor also contains $z=h$ and $w=h$. These six curves exhaust the divisor since $x^2$ is the degree-four quotient by the fourth roots of unity and the frame has one extra zero at $h$ on each side. Thus the reduced common zero set on the sixfold is where at least **two** of the three $K$'s vanish. It has dimension four and includes components other than the desired hybrids.

There is also a defect in the other direction. With a second slot collapsed and two slots free, a term with the second collapsed slot as spectator need not vanish. To retain the coordinate tori use the subspace $V'$ vanishing at $(0,0),(h,h)$ in each spectator slot. The six separate evaluations have rank six on the restricted space. The products with $V'$ have rank 67 and extend to sections vanishing on the whole marked reduced cycle. Indeed in a hybrid either one of the two $K$ slots is collapsed or at least one is on a graph. For a coordinate torus either a $K$ slot is collapsed or the spectator is.

The base set of $V'$ consists of the two marked pairs. For example in the paired eigenbasis all products except the two distinguished squares belong to $V'$. A common zero forces the two evaluation vectors to be supported in the same distinguished coordinate. The degree-five system separates points (also seen from the basis and the two divisors). Thus on the sixfold the 67-dimensional system adds exactly the marked coordinate tori to the previous base set. Extra fourfolds remain.

### Second-order loss

Keep the first and second graph motion determined by the nine equations. Allow **all** first and second section corrections for an added equation. On the open graphs the exact restriction space on the sixfold falls to

$$\mathbb Q\,K_iK_jK_k$$

in the rational coefficient model, or its complex span after base change. For the upper bound only six mixed derivatives are needed, the three pairs of distinct outgoing edges from $q$ and the three pairs of distinct incoming edges. Only blocks occurring in the 73-dimensional image can contribute. In each such block the computation uses the **whole** first lift space, including sections that themselves restrict to zero. The verifier checks transport of the six particular normal velocities for each collapsed slot. It does not assume that arbitrary second corrections respect permutations.

For the lower bound take the product of three $K$'s and the nonzero basis pair at $q$. Its gradient and all first heat restrictions vanish on the graphs. One must still allow ambient kernel terms in the first corrections. Back substitution recovers such corrections and the code checks the original restriction equations for every one of the 136 pairs. Hence the reduced zero set inside this sixfold now contains every locus where just one $K$ vanishes, of dimension five.

### Testing the 280 odd candidates

Write $P_y=\prod_i y_i$. Let $N_{ef,i}$ equal $P_y/2$ times the mixed second normal derivative in the scaled coordinates. From the even rows,
$$N_{ef,i}=-\frac{1}{32}\sum_s s_i R_{E_s,ef}\prod_{j\ne i}Y_j.$$
The code first checks $P_y R_{Q,ef}+\sum_i N_{ef,i}D_{w_i}Q=0$ on all nine rows, where the scaled derivative includes the frozen gauge. Multiplication by $P_y$ clears denominators on a dense open set.

For an added section the verifier reduces this expression modulo $P_y$ times the ambient restriction image and eliminates the free kernel terms from its first corrections. The pivots in the central variables give the obstruction on the central section. All 280 dimensions are included with every ordered slot arrangement. Exactly three independent combinations survive, and expansion in the free pair and the two graph slots gives identically zero hybrid first derivatives at both marks for all three. Thus there is **no augmentation** by these odd swaps giving even one nonzero hybrid gradient with this motion. The calculation also applies if the odd row is dropped while retaining the corrected eight even rows, since those already determine the point correction. Rechoosing the even rows' corrections is a different problem.

## 2. A further conditional restriction at the half-period

Assume the hypotheses of the [trace argument](README.md#boundary-of-the-degree-five-construction), including existence of an extension along the chosen one-parameter direction. The collapsed coordinates then start at order at least one. There is a further constraint for generic directions and generic points.

Use $\tau=\lambda t$ and scaled differences $u,v$ from $h$ at the collapsed pair. Use an exponential gauge centered at the mark so that the frame is odd there and the regular factors $x,y$ are even and odd respectively. In other slots use the gauge of the graph calculation centered at the chosen point. A changed linear gauge just translates the order-one velocities by a common constant. Let $u=\tau U+o(\tau)$ and $v=\tau V+o(\tau)$. In each even row the coefficient of $\tau^3$ has the form

$$
 a_s U^2+b_s V^2+l_s U+m_s V+c_s .
$$

The central pair order is four. At order one the leading quadratic comes from the diagonal heat derivative on the two quartic monomials. The order-two linear part comes from two heat edges on that quartic, one diagonal heat derivative on the cubic part of the first correction, and the second correction's linear part. The order-two constant vanishes identically in the other coordinates. Hence the unspecified third-order constant $c_s$ is the same on sheets over the same limiting point. Movement of the other coordinates by $o(1)$ cannot change this coefficient.

[Two expansions](verify_hybrid.py) compute the matrix with columns $a,b,l,m$ both by these formulas and by enumerating ordered heat derivatives. They agree modulo 1009 and have rank four for all twelve collapsed/free slot choices at the sample with identity graph slots. A nonzero minor proves generic rank four in characteristic zero. Rotation transports the rank statement to the other graph slopes. Subtract the equations of two sheets. The constant terms disappear, so the differences of $U^2,V^2,U,V$ all vanish. The collapsed velocities coincide. This leaves later separation and motion in other coordinates open. In particular this argument does not rule out all one-parameter families from the existence of a multivariable obstruction.

## 3. Cubic checks and the limit of second-order repairs

[The cubic verifier](verify_cubic.py) uses the frozen third derivative
$$J_3=D J_2-4dY^2 D.$$
To see the factor, differentiating the frozen gauge defect once gives $-2dY^2$ and there are two places for this term in passing from $D J_2$ to $J_3$.

For a triple of edge labels, take each of its three **positions** in turn as $e$ and call the remaining pair $f,g$. Up to the overall sign, the known target for the third section coefficient is

$$
 P_y\left(H_{efg}Q-\sum_e H_{fg}U_e+\sum_e H_eV_{fg}\right)
 +\sum_{e,i}N_{fg,i}\,D_{w_i}(H_eQ-U_e).
$$

[A separate Fourier calculation](verify_theta.py) checks all five one-variable basis jets through degree three at four complex points. The derivative in the last term acts on the ambient expression before restriction. The remaining third point correction is eliminated by the same sign and odd-row relations as at second order. Repeated labels retain their multiplicities. For a positive result the code reconstructs the target from allowed third coefficient columns. For a negative result it constructs a rational functional killing those columns and evaluating to 1 on the target.

| Triple of matrix entries | Fixed jet |
|---|---|
| 01, 02, 12 | passes |
| 01, 02, 03 | fails |
| 01, 12, 23 | passes |
| 01, 01, 02 | fails |
| 01, 01, 01 | passes |
| 00, 01, 02 | passes |

Finally reopen the second coefficients in the three pairs belonging to 01, 02, 03. Impose their second-order equations and include the induced changes of $N$ in the cubic equations. With the first coefficient choices fixed this is linear. Character projection is valid because the first choices respect the rotation action. The resulting 894 columns still admit a left certificate with value 1 on the target. Thus changing only the second coefficients cannot remove this obstruction. These are tests of specific Taylor coefficients. A single dense line can combine mixed terms and is not excluded by the table.

The next freedom to test is the first-order section corrections in the kernel of restriction, jointly with the induced change of the second normal velocities. The cubic expression then includes products of unknowns. No assertion here decides that nonlinear system, flatness across the crossings, or the Hodge conjecture.
