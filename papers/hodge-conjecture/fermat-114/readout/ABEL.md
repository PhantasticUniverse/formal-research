# A specified starting divisor and 18 differential parameters

The [trace test](../centres/TRACE.md) allows up to 334 points on the second curve. For the particular [theta construction](THETA.md) we can fix their initial positions, show that the local inverse exists there and reduce the right hand side of the local equations to 18 constants. Everything below is classical, conditional on the indicated cylinder comparisons. A local solution of the equations generally need not give a global divisor.

## Five fibres give a nonspecial start

Let $g=334$, and use the [regular basis](../pencil/FORMS.md) of the second curve
$$
 \omega_{ji}=v^i B_j(v) q^{-j}\,dv,\qquad 1\le j<114,\quad 0\le i<r_j.
$$
At each $s=1,\ldots,5$, choose any one root $q_s^{114}=-sD(s)^8/P(s)^9$. None is zero and all these fibres are unramified. Take the divisor $W_0$ consisting of
$$
 (s,q_s\zeta^l),\qquad 0\le l<n_s,\qquad
 (n_1,\ldots,n_5)=(113,96,55,55,15).
$$
Here $n_s$ is the number of $j$ with $r_j\ge s$. These 334 distinct points give an isomorphism on differential evaluations. To see this, write a form with coefficients $p_j(v)$ of degree $<r_j$ in place of $v^i$. If it vanishes at the points in the first fibre, the Vandermonde matrix with nodes $\zeta^{-j}$ forces every $p_j(1)=0$. At step $s$ all polynomials with $r_j<s$ have already vanished identically. On the others the same square Vandermonde argument gives $p_j(s)=0$ since $B_j(s)q_s^{-j}\ne0$. Induction finishes the proof. Therefore $h^0(K_{C_2}-W_0)=0$, $h^0(W_0)=1$ and the degree-$g$ Abel map is locally invertible there.

Take $x_0$ to be the marked point of $C_1$ and $y_0$ off $W_0$. Write line bundles additively. Use $t=K_{C_2}-W_0-(g-2)y_0$ in the theta formula. It has degree zero. Membership of $f(x)+j_2(y)+t$ in $\Theta$ means
$$
 h^0(K_{C_2}-W_0+y+f(x))>0
 \quad\Longleftrightarrow\quad h^0(W_0-f(x)-y)>0
$$
by Riemann–Roch in degree $g-1$. In particular $t\notin\Theta$ and the initial fibre is exactly $W_0$, including multiplicities by the fibre degree. Locally the moving divisor is the unique member of the linear system of $W_0-f(x)$.

## Differential equations

Write $T_j$ for the adjacency projector in [forms.csv](../pencil/forms.csv) acting on column coordinates. For unit $j$ with rank one, factor $T_j=w_j a_j$ with $w_j$ the tabulated primitive column and $a_j w_j=1$. Use the [first differential formula](../centres/TRACE.md) with each numerator $M_k$ in the [jet calculation](../centres/centres_review.md) to give $\xi_k$. Use the 18 units $k$ with age two on the first word and $j=-17k\bmod 114$. They give exactly the selected unit indices of the second projector. Write $\partial=d/d\beta$. With columns indexed by the moving points $P_l=(v_l,q_l)$ the system is
$$
 \sum_{l=1}^g v_l^i B_j(v_l)q_l^{-j}\partial v_l
 =
 \begin{cases}
  (a_j)_i\,h_k\,\xi_k/d\beta &\text{for a selected }j=-17k,\\
  0 &\text{otherwise}.
 \end{cases}
$$
Each $q_l$ follows its branch of the curve equation. The $h_k$ are constant scalars.

Indeed, differentiating the Abel sum gives the left hand side. On the right, the mixed class in the theta construction uses only the two unit packets, so only those slots can contribute. The adjacency correspondence is symmetric and its projector is self-transpose. Thus contraction with the selected second line factors through $T_j$ on that eigenspace. The [line calculation](../pencil/cylinder/CYLINDER.md#5-which-eigenspaces-of-the-line-curve-are-selected) and the unit translates of the $j=97$ calculation in [the readout](README.md#2-one-explicit-differential-suffices-for-nonvanishing) identify the corresponding first line as the span of $\xi_k$. All such entries are nonzero for this mixed class and the sign from $-f$ is absorbed in $h_k$. The constants are algebraic when the construction is over $\overline{\mathbf Q}$ since both sides are algebraic differentials. The constants need not be independent parameters of algebraic correspondences.

At the starting point the matrix on the left is exactly the invertible evaluation matrix above. Any fixed choice of constants gives unique formal series in $\beta+1$ in characteristic zero. To certify the desired moving divisor, the **unordered** branches must give rational data on $C_1$. For example one could provide the generic points as in [the field test](../centres/POINTS.md) and verify the $j=97$ identity with $h_1\ne0$ in the function field. Local invertibility and successful finite truncations do not establish this. The [subsequent comparison](../marked/SCALES.md) supplies the constants up to a simultaneous sign under its stated hypotheses. The [finite reconstruction](../marked/RECONSTRUCT.md) has yet to produce the global sheet functions at this degree.

## Reproduction

[solve.py](solve.py) checks the block sizes, all 18 index matches and each rank-one factorization. Its rational matrix has 334 rows, 18 columns and 54 nonzero rows. These are the coefficients of the right hand side after absorbing the first differentials into the inputs. It tests recovery of 18 rational input values and then one isolated input in slot 97. [Independent exact checks](solve.txt) and [SEGFAULT's solver](wasm.log) agree. For the second run use `python3 -IB solve.py --suite /path/to/lean_to_wasm_hypergraph_suite`. The matrix on the **left** is handled by the Vandermonde proof. The numerical controls concern the right hand side only.
