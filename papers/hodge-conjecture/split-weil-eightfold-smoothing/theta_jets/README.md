# Quadratic theta equations on the split Weil eightfold

**Scope.** We give a reproducible second-order section calculation on dense open subsets of the 64 determinant-one graphs in the [three-tier central cycle](../README.md). One choice of coefficients in degree five works for all 16 period directions and all 136 unordered pairs, with the same moving point for all nine equations on a graph. The point correction may depend on the graph and have poles at its boundary.

**The global deformation is open.** The central equations contain six-dimensional base loci. There is no inference of flatness, a fundamental class for a nearby fibre, or a solution of the Hodge conjecture.

**[Boundary and cubic follow-up](BOUNDARY.md).** With this graph motion the full first-order restriction to a collapsed sixfold falls from 73 dimensions to one at second order. The cubic coefficient for $B_{01}B_{02}B_{03}$ fails even allowing the second coefficients to vary with the chosen first coefficients held fixed.

**[Nonlinear follow-up](NONLINEAR.md).** The repeated triple 01, 01, 02 admits a repair. The star 01, 02, 03 fails with arbitrary first corrections in the prescribed rotation characters. Mixing characters defeats three specific tests while leaving another obstruction for that choice.

Run `sh replay.sh` in this directory with Python 3.10+ and NumPy (see [requirements](../requirements.txt)). Keep assertions enabled. The first eight scripts use integer and rational arithmetic. The last two use floating point. The arguments identifying the algebra with the geometric questions below are mathematical derivations, separate from the executable checks.

## Results at a glance

The tensor space is on $E^{2n}$ with $E=\mathbb C/(\mathbb Z+i\mathbb Z)$. A graph has $w_j=m_jz_j$, $m_j\in\mu_4$ and $\prod m_j=\omega$. The ideal in these tables is **only** the kernel of restriction to the union of these graphs. A lift allows a separate ambient section correction in each direction for the prescribed symmetric first displacement. “Opposite” is the **rank of restriction** to the graphs of determinant $-\omega$.

| Dimension | Degree | Ambient | Ideal | Opposite | Lift | Opposite after lift |
|---|---|---:|---:|---:|---:|---:|
| 4 | 3 | 81 | 6 | 4 | 3 | 1 |
| 4 | twisted 4 | 256 | 66 | 34 | 58 | 26 |
| 4 | 5 | 625 | 289 | 112 | 269 | 96 |
| 8 | 3 | 6,561 | 24 | 16 | 9 | 1 |
| 8 | twisted 4 | 65,536 | 3,600 | 1,552 | 2,416 | 368 |
| 8 | 5 | 390,625 | 121,057 | 29,440 | 75,216 | 9,167 |

The fourfold rows apply to **all four** determinants. Rotation of one $w$ coordinate transports a determinant to 1 and rescales the corresponding period directions invertibly. The eightfold calculation uses $\omega=1$.

The canonical subspace is spanned by subtracting the simultaneous swap of the two sides of a tensor with $\chi(b_j)-\chi(a_j)=k$ constant. Use $k=1$ for odd swaps, since $k=3$ repeats them up to sign. All $k=2$ swaps tested lift at first order and have zero opposite restriction. The last two columns below impose only the additional necessary crossing condition described later, with the eight even equations present.

| Degree | Even dimension | Odd dimension | Odd opposite | Odd lift | Opposite after lift | After crossing test | Opposite after test |
|---|---:|---:|---:|---:|---:|---:|---:|
| 3 | 8 | 16 | 16 | 1 | 1 | 0 | 0 |
| twisted 4 | 128 | 256 | 248 | 32 | 24 | 16 | 8 |
| 5 | 648 | 1,296 | 1,168 | 351 | 223 | 280 | 152 |

This corrects the proposed degree-five threshold at first order. In a complex SVD $V^\ast$ is returned, so the nullspace columns are `Vh[rank:].conj().T` at **both** kernel steps. Using the ordinary transpose already fails the kernel equation at $\omega=i$. Also preserve the tensor index order when appending a factor, e.g. `(old[:,:,None]*new[:,None,:]).reshape(len(old),-1)`. Stacking whole earlier matrices inside a loop over the last index reverses the tensor convention. [The independent theta test](verify_theta.py) includes the conjugation failure as a negative control and reproduces every fourfold row.

## From theta functions to finite matrices

Put $h=(1+i)/2$, $\Theta=[h]$, $s_d=\theta_{11}^{d-1}\theta_{00}$ at modulus $i$. Its divisor is $(d-1)[0]+[h]$. For odd $d$ this gives $d\Theta$ and for $d=4$ it gives $4\Theta\otimes P_h$ in line bundle notation. The twisted multipliers under $1,i$ are $-1,-\exp(4\pi-8\pi i z)$.

Write $\kappa=\theta_{11}'(0)/\theta_{00}(0)$, $u=\kappa z$, $x=(\theta_{00}/\theta_{11})^2$, $y=x_u/2$, $Y=y/x$. The square-lattice identities are

$$
 y^2=x^3-x,\quad y_u=3x^2-1,\quad Y^2=x-x^{-1},\quad Y_u=G=x+x^{-1}.
$$

Indeed $x$ has divisor $2[h]-2[0]$, principal term $u^{-2}$ and $x(iz)=-x(z)$. Its other two finite branch values are $1,-1$ by the half-period theta translations. Comparing poles and ramification gives the cubic with leading coefficient 1. For $f=x^r y^j$ with $j=0,1$, the orders of $s_df$ at $0,h$ are $d-1-2r-3j,1+2r+j$. The resulting $d$ independent sections have meromorphic factors $1,x,Y$ in degree three, adding $y$ in twisted degree four and $x^2$ in degree five. Their characters are $\chi(f)=2r+j\bmod4$ after division by $s_d$. The section eigenvalues after removing the common exponential are $i^{d-1+\chi(f)}$. Twisted degree four has each eigenvalue once and two sections of each parity. At $0,1/2,i/2,h$ the counts of nonzero basis sections are $1,2,2,1$ respectively.

For $S=\left(\begin{smallmatrix}0&B\\ B^t&0\end{smallmatrix}\right)$, $T=I+tS$, the period is $\Omega=iT^{-1}(I-tS)$. In unnormalized coordinates the heat formula is

$$
 g_t(Z)=\det(T)^{-1/2} e^{\pi d Z^t T^{-1}Z/2}
 \theta(T^{-1}Z,\Omega)
 =\exp\left(-\frac{t}{2\pi d}\partial^t S\partial\right)g_0(Z).
$$

Here $\theta$ is a level-$d$ theta series with frequency exponent $\pi i k^t\Omega k/d+2\pi i k^t T^{-1}Z$ and the fixed characteristic phase. The equality follows on each Gaussian term by completing the square. Scalar gauges are common to all sections.

Set $P(z)=\pi z+\tfrac12(\log(\theta_{11}\theta_{00}))'$. Then $P(iz)=-iP(z)$ and $P(z+\ell)=P(z)+\pi\bar\ell$ for a lattice vector $\ell$. The periodic part $P-\pi\bar z$ is the average of the two periodic zeta functions at $0,h$ by residues and oddness. Also $P'=-\kappa^2Y^2/2$ by comparing double poles and the rotation law. In each coordinate remove the linear exponential with slope $dP(z)$ at the evaluation point. Commuting this fixed exponential through the heat operator shifts the point to $Z+tSP(Z)/\pi$ up to a scalar. In particular the normal velocity on a graph is

$$
 \dot w_i-m_i\dot z_i=\sum_j (B_{ji}-m_i m_j^{-1}B_{ij})P(z_j)/\pi .
$$

Dividing the gauged derivatives by the central section factor gives the scaled first derivative $D=2\partial_u+(2-d)Y$ and second derivative $J_2=D^2-2dY^2$. The extra term is essential because the linear gauge is frozen at the point. Each edge $e=(p,q)$ contributes $-\lambda t B_e$ times the two derivatives at $z_p,w_q$, where $\lambda=\kappa^2/(4\pi d)$. Repeated coordinates use $J_2$.

[Exact block computation](verify_blocks.py). A tensor $\prod a_i(z_i)b_i(w_i)$ restricts after common factors to $\prod a_i b_i$ times $\prod m_i^{\chi(b_i)}$. The blocks are indexed by the pair totals $\chi(a_i)+\chi(b_i)$ and the vector of $\chi(b_i)$ modulo common shift. These are simultaneous characters under coordinate rotations preserving the determinant. The graph restriction at determinant one within a block reduces to the identity graph. For the opposite sign use the factor $(-1)^{\chi(b_0)}$. An edge decreases the totals at $p,q$ and the second character at $q$ by one each. Thus only the corresponding target block can contribute to the correction. The code reduces Laurent products by $y^2=x^3-x$, annihilates the ambient restriction image by its left kernel, stacks **all** ordered edges and computes the common kernel. Orbit counting removes permutations and common shifts. The full ambient count is checked.

### Central support and ranks

At either collapsed mark $z_q=w_q=0$ or $z_q=w_q=h$ only one basis section can be nonzero. Different characters in that pair force each monomial to vanish. Thus the canonical swaps vanish on all 64 graphs by their character identity, all 192 hybrids and all six coordinate types by a collapsed pair, including the paired choices of the two marks. In the normal velocity formula the diagonal term cancels and each remaining pole is at a different slot from the differentiated one. That undifferentiated pair cancels its simple pole.

This also exhibits the problem with cutting out the cycle. **Every such equation vanishes on the whole sixfold obtained by fixing just one pair.** Hybrid rank is at most two. At a coordinate torus two pairs vanish separately and all gradients vanish. These statements concern reduced supports.

The finite-field samples modulo 1009 give the following lower bounds for the odd first-order space on the identity graph and the two hybrid types, before and after the crossing filter. A nonzero minor there is a witness in characteristic zero by the integral formulas. A zero in this table alone gives no upper bound.

| Degree | Before $(S,H_0,H_h)$ | After $(S,H_0,H_h)$ |
|---|---|---|
| 3 | $(1,0,1)$ | $(0,0,0)$ |
| twisted 4 | $(4,1,1)$ | $(4,0,0)$ |
| 5 | $(4,2,2)$ | $(4,2,2)$ |

The degree-five ranks reach the geometric upper bounds. The even first-order space has sampled ranks $(4,0,0)$ in each degree. The **specific nine** equations below have graph rank four and zero gradients at both hybrid marks, as their pair orders show.

## Common second-order corrections

Let $s_0=1$ and $s_j=\pm1$ otherwise. Suppress the common factors $\prod s_d(z_i)s_d(w_i)$ and write

$$
 E_s=\prod_{s_i=1}x(w_i)\prod_{s_i=-1}x(z_i)-\text{swap},\qquad
 F=\prod_i Y(w_i)-\prod_i Y(z_i).
$$

In dimension four these are the three degree-three lifts. In dimension eight there are eight even equations and a ninth, odd equation. The successful degree-five change is

$$
 \boxed{F_*=\prod_i x(z_i)x(w_i)\,F=\prod_i x(z_i)y(w_i)-\prod_i y(z_i)x(w_i).}
$$

It is a valid section in the degree-five frame, still separating on a dense open of every negative graph. It changes the orders at the collapsed pairs. Simply carrying $F$ unchanged into the larger frame fails.

Let $H_e$ and $H_{ef}$ denote the graph restrictions of the scaled heat derivatives without their signs. For each central equation $Q$ use theta coefficients

$$
 Q+\lambda t\sum_e B_e U_e+\tfrac12\lambda^2 t^2\sum_{e,f} B_eB_f V_{ef},\qquad V_{ef}=V_{fe}.
$$

We require $U_e|=H_e Q$. The residual for one mixed derivative before the second point correction is

$$
 R_Q=H_{ef}Q-H_e U_f-H_f U_e+V_{ef}|.
$$

The same $U_e$ must work for every pair containing $e$. The residual vector must lie in the image of the central normal derivative. On the identity graph the $i$th normal entries for the even and odd rows, in $u$ coordinates, are respectively

$$
 2\left(\prod_j x_j\right)s_iY_i,\qquad M G_i\prod_{j\ne i}Y_j ,
$$

where $M=1$ for $F$ and $M=\prod x_i^2$ for $F_*$. On the open set where all $x_i,Y_i$ are finite and nonzero, the even rows have full normal rank. Fourier inversion in the free signs gives two equivalent requirements taken together.

1. The even residual has no Walsh coefficient of degree at least two in the free signs.
2. With $A_i=\sum_s s_iR_{E_s}$ and $N=2^{n-1}$, the odd residual satisfies
   $$2N\left(\prod y_i\right)R_{\rm odd}=M\sum_i G_i\left(\prod_{j\ne i}Y_j^2\right) A_i.$$

These tests eliminate the point correction without choosing a different correction for each equation. Rotation transports the identities to all determinant-one graphs because the corrections use the prescribed character blocks. Conversely, a solution of this linear matching problem can be projected to these blocks by averaging over rotations, transforming the directions and the section characters as well.

### A specific failure and a successful replacement

[The original subsystem](verify_crossing.py) passes all ten direction pairs in dimension four (coefficient and augmented ranks 40 and 40). It also passes the ten pairs from a directed four-cycle in dimension eight (84 and 84). In dimension eight a single mixed pair $B_{01}B_{02}$ or $B_{01}B_{21}$ already fails for the original $F$.

| Degree | Rank | Augmented rank | Absolute value of exhibited dual pairing |
|---|---:|---:|---:|
| 3 | 5 | 6 | 2,304 |
| twisted 4 | 36 | 37 | 4,096 |
| 5 | 148 | 149 | 6,400 |

The verifier constructs a left functional supported on the odd matching equation, checks it kills every column, and evaluates it on the right side. These failures are specific to the indicated subsystem and displacement.

[The replacement verifier](verify_escape.py) uses permutation symmetry to solve for first coefficients and one second coefficient system per pair orbit. There are two edge orbits and eleven pair orbits, with 205 first and 2,498 second variables in this construction. The code then expands the solution, checks the allowed character of every nonzero term, and checks the first restrictions and both residual identities **again without orbit reduction**. This covers $9\cdot16=144$ first and $9\cdot136=1,224$ second restrictions. Calling `verify_escape.test()` returns the two rational coefficient dictionaries. Each key records a section index and an edge or unordered edge pair. Each monomial is a tuple of paired $(r,j)$ indices for $x^r y^j$.

### Where the obstruction occurs

For the crossing filter in the first table of canonical swaps, keep all eight even equations. Choose three distinct slots $p,q,r$. On the identity graph take $z_q,z_r$ at either nonfixed half period $1/2,i/2$, independently. The graph with signs flipped at $q,r$ also passes through this point. Let $z_p$ approach $T=0,h$ with local coordinate $\xi=z_p-T$. All other slots stay generic.

Every odd-swap monomial vanishes separately in slots $q,r$ because one factor there has odd meromorphic parity. Thus the gradient vanishes at their common crossing. Write $a(\xi)$ for the coefficient of $\delta w_q\delta w_r$ in the quadratic part in a regular local frame. It vanishes at least once at $\xi=0$. The two directions $B_{pq},B_{pr}$ give velocities $A=P(z_p)/\pi$ in $w_q,w_r$ respectively, with bounded velocities in slot $p$. These are common velocities at the meeting point in consistent local lifts by the quasiperiod of $P$.

In a local trivialization of the total family denote the full first variations of the equation by $L_q,L_r$ (including the heat variation). Differentiate the first-order identities along $z_r$ on the two graphs and subtract. The slope changes from $1$ to $-1$, giving $\partial_{w_r}L_q=-aA$. The other identity gives $\partial_{w_q}L_r=-aA$. Terms differentiating the velocity multiply the zero gradient. Terms involving the central Hessian and the bounded slot-$p$ motion vanish because the two other slots vanish separately. Thus the mixed residual at this crossing has singular part $a A^2-2a A^2=-a A^2$ up to regular terms.

Even allowing meromorphic second point corrections on the open graph cannot supply a constant term here. Inverting the even rows at fixed generic $z_p$ divides the $i$th component by $Y_i$ times a local unit. In the odd row the $q$ component then has a factor $Y_r/Y_q$, the $r$ component has $Y_q/Y_r$, and the others have $Y_qY_r$, all times regular functions of the two independent local parameters. None has a joint Laurent constant term. Thus the simple pole in $\xi$ must vanish, forcing $a'(0)=0$. The function `spot` evaluates this coefficient up to common nonzero factors, using $x=\pm1$ at the two half periods. Rotation and permutation give the other tests. Dimension four lacks the three distinct slots. The test is necessary in this setting and does not assert sufficiency for the surviving space.

## Boundary of the degree-five construction

The nine equations have pair orders $(6,3)$ for (even, odd) at 0 and $(4,5)$ at $h$. They impose no first derivative there. [The local check](verify_boundary.py) verifies the following initial forms and the orders of **this particular** solution's corrections. The implication about a family below requires additional geometric hypotheses.

Take a hybrid with slot $q$ collapsed at $h$, a free slot $p$ and two graph slots. Use $u,v$ here for the **unscaled** differences $z_q-h,w_q-h$. Set $c=B_{qq}/(\pi d)\ne0$. At the scale $u=\sqrt t\,U$, $v=\sqrt t\,V$ only the heat operator $\exp(-ct\partial_u\partial_v)$ contributes to the leading terms from the central equations. The first coefficient corrections have pair order at least 3 for the even and 4 for the odd rows, the second at least 1 and 3 respectively. Each first odd term contains both variables. The initial forms up to units are

$$
 (UV-3c)(A_s U^2-B_s V^2),\qquad
 ((UV)^2-6cUV+6c^2)(A U-B V).
$$

Indeed the central monomials at this mark have exponents $(3,1),(1,3)$ and $(3,2),(2,3)$. Two even rows exchange just the free choice of $x(z_p),x(w_p)$, giving an invertible coefficient matrix generically. A nonzero split therefore has $UV=3c$. The odd quadratic factor there is $-3c^2$, forcing

$$
 U^2=3c\,B/A,\qquad B/A=\text{constant}\cdot Y(z_p)/Y(w_p).
$$

The constant is a nonzero fourth root of unity from the graph slots.

**Conditional trace restriction.** Suppose an analytic completion with these section jets has a finite flat local projection to the hybrid coordinates and $t$ through a generic point of $w_p=1/2$, with $z_p$ generic, with just the collapsed sheets over the central fibre. Use the indicated local differences for the collapsed coordinates and suppose the sheets have Puiseux expansions at generic base points. Then those sheets cannot split at nonzero square-root scale at $h$. Here are the details.

* Let $a\le b$ be the two positive orders in $t$, exchanging coordinates as necessary. If $a<1/2$, the lowest even terms have competing weights $3a+b$ and $1+2a$. Two independent rows rule out a leading cancellation unless $a+b=1$. In that case the product of leading coefficients is $3c$. The odd leading weight is $2+a$ from the three terms of the heat polynomial on the dominant monomial. The terms from the first correction have weight at least $1+3a+b=2+2a$ since each contains both variables. The second correction has weight at least $2+3a$. Each heat edge costs 1 and lowers weight by at most $a+b=1$, with equality only for the collapsed diagonal. The odd leading coefficient is therefore nonzero, a contradiction.
* Thus $a\ge 1/2$. If equality occurs, the initial forms force both orders to be $1/2$. The coefficient of $t$ in the finite flat trace of $u^2$ is then the number of such sheets, counted with multiplicity, times $3c B/A$. It must extend holomorphically. But $Y(w_p)$ has a simple zero at $1/2$ and $Y(z_p)$ is generically a unit. There is no sign cancellation in the squares.
* If $1/2<a<1$, the even diagonal heat terms of weight $1+2a$ dominate. All terms of order $t^2$ in those rows have pair order at least one, since the double diagonal derivative kills the central degree-four monomials. The two even rows again give a contradiction. The same dominant term arguments cover one identically zero coordinate.

This leaves orders at least one under those hypotheses. It does not exclude a different choice of corrections, another projection or another central presentation. No compatible cover on the coordinate tori or extension through the quartic crossing is constructed.

## Independent numerical checks

[Direct theta test](verify_theta.py) checks the spin multipliers, evaluations at torsion, direct four-variable lattice derivatives and the twelve fourfold kernel calculations. [Finite-parameter test](verify_finite.py) differentiates Fourier sums by frequency moments independently of the Laurent jet formulas, with a dense full-rank complex $B$ and one sampled point per graph. It fits the second normal term using only even rows, then checks all rows. In the eightfold run, normalized first and second errors were below $10^{-9}$ and $10^{-8}$.

Finite nonzero $t$ uses a complex full-rank direction in dimension four and a dense **rank-one** direction in dimension eight to factor the actual lattice sum by two frequencies. The latter has all sixteen entries nonzero. The maximum absolute section residual is normalized row by row by the central absolute monomial sum. Two frequency cutoffs agree within $10^{-9}$ in these tests.

| $t$ | Fourfold, degree 3 | Eightfold, degree 5 |
|---:|---:|---:|
| 0.05 | 9.66e-5 | 1.99e-2 |
| 0.025 | 1.24e-5 | 2.87e-3 |
| 0.0125 | 1.57e-6 | 3.83e-4 |
| 0.00625 | 1.97e-7 | 4.93e-5 |

The decay is consistent with a quadratic jet. These are truncated floating-point evaluations at sampled points, with no certified tail bound and no claim of vanishing at finite $t$.
