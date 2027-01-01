# Leaf 92 geometry • a two-way test, a middle-dimensional reduction and a control

**Scope.** This is a classical argument for the [CycleSamples statement](https://github.com/PhantasticUniverse/formal-research/blob/35379283154ce61d8c55dd350fd379d3c07580a5/papers/hodge-conjecture/leaf-92-cycle-samples/Bridge.lean). It uses Hennyrick's OMA conventions, William7743's [geometric input](https://github.com/lefttosolve2/open-math-agents/blob/152b95b9506ec0e0765c7728cd88c4e9d2250955/reductions/wp-hodge-conjecture.R3.H2.R3.H1.R1.H1.R1.lean), Zihanbubu's [downstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/420348) and the [published conditional bridge](https://github.com/PhantasticUniverse/formal-research/tree/35379283154ce61d8c55dd350fd379d3c07580a5/papers/hodge-conjecture/leaf-92-cycle-samples). The statements below are paper-level. The open input reduces to detection of primitive middle Hodge classes on proper algebraic subsets. The example supplies an actual instance of all the geometric conditions. The exceptional Fermat classes remain open here.

## 1. A topological cycle suffices, and the samples force a proper detector

Let $d=s+1=\dim_{\mathbf C}X$ and $1\le k\le s$. Fix the admissible data in `CycleSamples`, including the retraction, radius, cover and prescribed interpolants. Write $\alpha=[\mathop{\mathrm{Re}}\nolimits\eta|_X]\in H^{2k}(X,\mathbf Q)$, using rational singular cohomology. The tangent hypotheses include all chart directions and give a closed form of type $(k,k)$. Smooth singular homology computes singular homology. For simplices smooth up to an ambient neighborhood of the closed parameter simplex, multiply a local extension by a cutoff equal to one there to obtain the global ambient extension required by OMA. Hence the rational-period hypothesis gives the rational class, and positivity gives $\alpha\ne0$. Only smooth cycles are used for rationality.

The following three conditions are equivalent for these data.

1. The output of `CycleSamples` holds.
2. Some proper projective subset $Z\subset X$ satisfies $\alpha|_Z\ne0$.
3. Some single homogeneous equation, nonzero on at least one point of $X$, cuts out a subset of $X$ on which $\alpha$ restricts nontrivially.

**2 implies 1.** By universal coefficients there is a finite **continuous** singular rational $2k$-cycle $b$ in $Z$ on which the class evaluates nontrivially. We never integrate the form on these continuous simplices. Barycentrically subdivide the whole chain enough that each image has diameter less than $\min(\epsilon,r)$. The subdivision operator respects faces and preserves the homology class. Index distinct vertex images by a finite list. For each choose a lift of norm one in the prescribed norm and a cover label at distance less than $r$. Collect coefficients of simplices with the same ordered vertex tuple. The boundary equation gives exactly the alternating identity against every rational array, also when some vertices repeat. The evaluation rank is bounded by the degree-$e$ Hilbert function of $Z$, since evaluation factors through the homogeneous coordinate ring. Its dimension bound $\dim Z\le s$ gives one integer $C$ for all $e$ by the Hilbert polynomial and finitely many low degrees.

Replace each simplex by the prescribed interpolation of its **labels**. Its affine combination before retraction stays within $2r$ of the original image point at the same parameter by convexity and the diameter bound. Straight interpolation from that original point to the affine combination, followed by $R$, gives a continuous homotopy in $X$. It agrees on common faces because barycentric maps insert zero and the labels depend only on vertex images. The ordinary prism identity gives homologous cycles in $X$. The new chain is smooth as required since its interpolants are smooth ambient maps on the affine parameter space. Its actual period equals the original cohomological pairing. This proves the assertion with the same rational nonzero value for all meshes and covers. No smooth triangulation of the possibly singular $Z$ enters.

**1 implies 3.** Choose one $e$ with $h_X(e)>C(e+1)^s$ by the degree-$d$ Hilbert polynomial. Choose a basis of the degree-$e$ coordinate ring represented by homogeneous polynomials. At mesh $\epsilon_j\downarrow0$ with $\epsilon_j<r$ the sampled evaluations have a nonzero kernel on that basis. Normalize a kernel vector to Euclidean length one and pass to a subsequence converging to a unit vector. It defines a fixed homogeneous $P$ nonzero on $X$. All sample points approach $Z=X\cap V(P)$ uniformly in distance. Indeed, any contrary subsequence of their unit lifts has a convergent subsequence with nonzero limit, where the limiting equation vanishes. This also gives $Z\ne\varnothing$.

Turn the rational tuple weights into chains in $X$ by applying $R$ to affine interpolations of the **actual projected vertices**. Only nonzero tuples matter. Their affine combinations lie within $\epsilon_j$ of a vertex. The label versions lie within $r+\epsilon_j$ of that vertex. Straight interpolation between the two affine expressions followed by $R$ stays in $X$. On each side use the same interpolation rule for all faces. Small tuples are closed under taking faces, so the weight equation, tested against individual face indicators, gives cycles and the prism identity again applies. Thus the actual-vertex chains have nonzero pairing as well. Uniform continuity of $R$ near compact $X$, and $R|_X=1_X$, put these latter chains in arbitrarily small neighborhoods of $Z$.

The compact semialgebraic pair $(X,Z)$ admits a compatible finite triangulation, for instance by [Ohmoto–Shiota, §2.1](https://arxiv.org/pdf/1505.03970#page=3). OMA's Hermitian projector model is semialgebraic by the homogeneous formulas. After barycentric subdivision the subcomplex of $Z$ is full. The open set where the sum of barycentric coordinates on its vertices is positive retracts onto it by normalizing these coordinates, with straight-line homotopy in each simplex. If $\alpha|_Z=0$, the class would vanish on that neighborhood, contradicting the chains. This proves 3. **3 implies 2** immediately.

Thus the existence question is independent of the chosen admissible cover. The argument uses all-degree rank control with a common $C$. It need not apply to an arbitrary list depending on an average-minor tolerance.

### A single degree suffices

For a candidate mesh sequence it suffices to impose **one** rank test. Fix some degree $e>0$ and a basis of the degree-$e$ coordinate ring of $X$. Require that every mesh in a sequence tending to zero admits data satisfying the other sample conditions and rank **strictly less than $h_X(e)$** on this basis. The argument above gives a degree-$e$ detector. Conversely, sampling on a detector of degree $e$ gives the strict inequality. Its rank at any other degree $a$ is at most
$$
 h_X(a)-h_X(a-e)
$$
with $h_X(j)=0$ for $j<0$, because the coordinate ring of connected smooth $X$ is a domain and multiplication by the equation is injective. This recovers one uniform growth constant from the Hilbert polynomial. The period can be normalized to one by rescaling the rational weights.

If $C$ is already given, $e=d!C$ suffices for $C>0$. Indeed a general linear projection onto $\mathbf P^d$ is dominant and supplies $d+1$ algebraically independent linear forms. Hence $h_X(e)\ge\binom{e+d}{d}\ge(e+1)^d/d!>C(e+1)^{d-1}$. For the degree-114 fourfold control below, taking $C=1$ even $e=4$ works because $h_X(4)=126>125$. The missing step is obtaining such a bound uniformly as the mesh tends to zero. One finite rank drop alone need not persist.

### A positive mesh threshold at fixed degree

For fixed $(X,e)$ one can even replace the shrinking sequence by one sufficiently fine mesh, with a **non-effective** threshold. For each unit coefficient vector $p$ on the chosen basis, choose a retracting open neighborhood $U_p$ in $X$ of $Z_p=X\cap V(P_p)$. Compactness gives an open coefficient neighborhood $O_p$ and $\delta_p>0$ such that all $Z_{p'}$, $p'\in O_p$, have their relative $\delta_p$-neighborhood contained in $U_p$. Otherwise a converging sequence of violating points would limit to $Z_p\setminus U_p$. Take a finite subcover $O_{p_i}$ and the minimum $\delta$ of those radii. This yields a finite list of proper detector candidates, independent of $\alpha$.

Choose $0<\epsilon_*<r$ so that $\|y-x\|<\epsilon_*$, $x\in X$, implies $\|R(y)-x\|<\delta$ by compactness. A sample passing the strict rank test at this mesh has its vertices on some $Z_{p'}$. Section 1's actual-vertex interpolation lies entirely in $U_{p_i}$ for any selected $O_{p_i}$ containing $p'$. Hence one of the **finite list** $Z_{p_i}$ detects the class. Conversely a degree-$e$ detector supplies every mesh. The threshold depends on $X,e,R,r$ and the chosen finite cover of coefficient space. An arbitrary computational mesh cannot be declared sufficiently fine without certifying this inclusion or otherwise controlling its error.

For an alternative finite list, partition the incidence $\{(p,x):x\in Z_p\}$ over the coefficient sphere by [Hardt's semialgebraic triviality theorem](https://simons.berkeley.edu/sites/default/files/docs/2200/slidesbasu.pdf#page=32), and refine the base pieces into path components. On each piece the inclusions of the identified fibres into the fixed $X$ are homotopic along paths by composing the trivialization with projection to $X$. Thus **the image subspace in rational homology agrees exactly** on a piece. One representative per piece suffices, even if the fibre itself is singular. Neither argument bounds the required degree across instances.

## 2. Which Hodge classes actually require work?

Use $L$ for the hyperplane class. The hypothesis on every smooth dimension-$s$ subvariety gives zero restriction to a smooth hyperplane section by de Rham comparison. Gysin gives $L\alpha=0$. Hard Lefschetz makes this impossible for $2k<d$. Otherwise put
$$
 q=d-k\ge1,\qquad t=d-2q\ge0,\qquad
 \alpha=L^t\beta,\quad L^{t+1}\beta=0 .
$$
Hard Lefschetz gives a unique nonzero rational primitive $(q,q)$ class $\beta$. In particular
$$
 (-1)^q\int_X \alpha\beta>0
$$
by Hodge–Riemann. If $\beta$ is supported in positive codimension, meaning it vanishes off some proper $Z$, Poincaré duality with supports gives a rational $2k$-cycle in $Z$ pairing nontrivially with $\alpha$. This proves the witness whenever $\beta$ has geometric coniveau at least one, without needing an algebraic cycle of pure codimension $q$ representing it.

For $q=1$ one even gets a contradiction to the smooth-divisor hypothesis. Lefschetz $(1,1)$ represents a multiple of $\beta$ by a line bundle. Twist by a high power of $L$ and subtract that power to express it by smooth divisors via Bertini. Every one of these divisors pairs to zero with $\alpha$, contrary to the displayed inequality. Thus the first outstanding middle case has $(d,k)=(4,2)$.

## 3. A linear projection transports a detector from a very general middle section

Here is a direct reduction when $t>0$. It needs no assertion about algebraicity of the detector's dual homology class. Take a general linear system of $t+1$ hyperplanes with smooth base $B$ of dimension $2q-1$. On $\pi:\widetilde X=\mathop{\mathrm{Bl}}\nolimits_B X\to X$ with exceptional divisor $E$, let $f:\widetilde X\to\mathbf P^t$ be the resolved projection. A general fibre $Y$ identifies with a smooth dimension-$2q$ linear section of $X$ because $B$ is Cartier there.

For the inclusion $i:B\to X$, weak Lefschetz gives surjectivity in degree $2q-2$. Its dual Gysin map is injective on $H^{2q}(B)$. Since $i_* i^*\beta=L^{t+1}\beta=0$, we have $i^*\beta=0$. Hence $[E]\pi^*\beta=0$ and
$$
 \boxed{\pi^*\alpha=(\pi^*L-[E])^t\pi^*\beta=f^*[\mathrm{pt}]\,\pi^*\beta.}
$$
On $Y$ the restriction $\beta_Y$ is nonzero by weak Lefschetz. It is primitive because $L\beta_Y$ pushes forward to zero and the Gysin map from $H^{2q+2}(Y)$ is injective, dual to weak Lefschetz in degree $2q-2$.

**Transport criterion.** Suppose for very general such $Y$ there is a proper projective subset detecting $\beta_Y$. Then some proper projective subset of $X$ detects $\alpha$.

First pass to a smooth projective source over the detecting subset. In fact any proper detector is contained in a hypersurface section still detecting the class. A resolution of that section detects it by strictness of weights and the injection of the top weight quotient into the cohomology of a resolution, as in [Saito, §1.2](https://arxiv.org/pdf/0806.1461#page=5). Choose a detecting component $T_y$ of dimension $b\le2q-1$. A possible alternative is to assume directly that smooth projective sources with a detecting pullback have been supplied.

Embed graphs of maps from these smooth sources in the relative product of the fibres with projective spaces. There are countably many choices of projective dimension and Hilbert polynomial. On each smooth connected stratum of the locus of smooth source fibres the pullback of $\pi^*\beta$ is a flat section, so its nonvanishing is constant. One detecting stratum dominates $\mathbf P^t$ since a countable union of proper closed subsets cannot contain very general points. Choose a closed point of its generic fibre, take the closure and shrink to obtain a finite étale multisection over a dense open. Compactify the induced family by taking its graph closure and a projective resolution preserving the smooth open. This gives a smooth projective source $T$, a morphism $g:T\to\widetilde X$, and $h=fg$ with smooth general fibre $F$ of dimension $b$, possibly disconnected. We have $\dim T=t+b\le d-1$, and $\gamma=g^*\pi^*\beta$ restricts nontrivially to $F$.

To verify the top-degree pairing, decompose $\gamma|_F=\sum_a H^a p_a$ into primitive components with respect to a fixed ample class $H$ from $T$. Each $p_a$ of type $(q-a,q-a)$ is monodromy invariant by uniqueness of the decomposition. The class
$$
 \delta_F=\sum_a(-1)^{q-a} H^{b-2q+a}p_a
$$
has degree $2b-2q$ and is invariant. The occurring exponents are nonnegative by the Lefschetz decomposition. Orthogonality and Hodge–Riemann give $\int_F\gamma|_F\,\delta_F>0$. By the [global invariant cycle theorem](https://www.math.ens.psl.eu/~charles/AH.pdf#page=21), lift $\delta_F$ to a rational class $\delta$ on $T$. Therefore
$$
 \int_T g^*\pi^*\alpha\,\delta
 =\int_T h^*[\mathrm{pt}]\,\gamma\,\delta
 =\int_F \gamma|_F\,\delta_F>0 .
$$
The proper image $\pi g(T)$ is the required detector. The argument uses a detector on a very general fibre. One special fibre can fail the spreading step.

Consequently the outstanding universal case can be confined to primitive middle classes of type $(q,q)$ on dimension-$2q$ varieties. If a smooth divisor already detects the middle class, use it directly. Otherwise the middle input of `CycleSamples` is available classically by taking the signed Poincaré dual of the primitive class as the testing cycle. Hodge–Riemann gives positivity, type gives the off-diagonal condition, and a smooth real closed representative extends to the ambient space by a tubular projection and a cutoff. The required smooth retraction on a small tube extends as an ambient vector-valued map by a cutoff too. Section 1 then gives a detector on that fibre from the hypothetical middle statement. This is the classical generalized Thomas hyperplane problem, addressed in [Thomas](https://arxiv.org/abs/math/0212216) and [Saito](https://arxiv.org/abs/0806.1461). The reduction leaves its central existence assertion open.

## 4. A nonvacuous Fermat control with explicit singular detector

Take the degree-$m$ Fermat $X$ in $\mathbf P^{2q+1}$ with $q\ge2$, $m\ge2$, $k=q$, $s=2q-1$. Choose $\rho^m=-1$ and
$$
 \Pi=\{x_{2j}=\rho x_{2j+1},\ 0\le j\le q\}\simeq\mathbf P^q,\qquad
 \alpha=(-1)^q(m[\Pi]-L^q).
$$
The cycle $c$ is the oriented fundamental class of $\Pi$ represented by a smooth singular rational cycle. Its off-diagonal periods vanish by dimension and type. Use a real harmonic representative of $\alpha$ and the ambient extension above. The normal sequence on $\Pi$ gives total Chern class $(1+h)^{q+1}/(1+mh)$, where $h=L|_\Pi$. The coefficient of $h^q$ is $(1-(1-m)^{q+1})/m$. Thus
$$
 \int_\Pi\alpha=(m-1)^{q+1}>0.
$$
Every smooth divisor of $X$ is ample by the Picard calculation from weak Lefschetz and the exponential sequence. Weak Lefschetz on each such divisor gives surjectivity from $H^{2q-2}(X)$, spanned by $L^{q-1}$. Pairing $\alpha$ with that power and the divisor class gives zero since $\int_X \alpha L^q=0$. Poincaré duality proves the required zero restriction to **every** smooth divisor.

The single hyperplane $x_0=\rho x_1$ cuts a singular cone containing $\Pi$. Its restriction of $\alpha$ is nonzero. For the samples one can work directly on $\Pi$, with $C=1$ from $\binom{e+q}{q}\le(e+1)^q\le(e+1)^s$. On the degree-114 fourfold this gives self-intersection $12657$ and the same positive rational period $1442897$ at every mesh.

This control cannot supply the exceptional packet. Simultaneous rotation by a primitive $m$-th root in any paired coordinates preserves $\Pi$ and its orientation. A character pairing nontrivially with the plane must therefore have complementary exponents in each pair. None of the three degree-114 packet words in [the project pairing model](https://github.com/PhantasticUniverse/formal-research/tree/35379283154ce61d8c55dd350fd379d3c07580a5/papers/hodge-conjecture/fermat-114) has even one complementary pair. See also the [linear cycle period calculation of Villaflor Loyola](https://arxiv.org/pdf/1812.03964#page=20). The [integer replay](plane_control.py) checks the numerical controls in [plane_control.txt](plane_control.txt). The proof of the general statements above is independent of those finite checks.
