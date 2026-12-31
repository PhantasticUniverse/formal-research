# A sufficient quadratic test for a stable deformation

This test applies to the smooth polystable sums in [SEEDS.md](SEEDS.md). It gives a way to check a proposed smoothing using only first extensions and their products. Existence of a passing collection of arrows for the non-PSD target is open.

Let $E=\bigoplus_i L_i\otimes V_i$ on the fixed polarized flat hyperkähler torus, grouping isomorphic line bundles. Assume the lines have hyperholomorphic unitary connections. Write $d=\bar\partial_{\mathrm{End} E}$. Take an element

$$
e=(e_{ji})\in \bigoplus_{i,j} H^1(L_jL_i^{-1})\otimes\mathrm{Hom}(V_i,V_j).
$$

**Sufficient conditions.**

1. For every $i,k$, $\sum_j e_{kj}\cup e_{ji}=0$ in the indicated second extension group, including all diagonal equations.
2. If $W_i\subseteq V_i$ are subspaces carried into $W_j$ by every coefficient matrix of every $e_{ji}$, then the family is zero or full. This includes loops. The test is basis-independent.

**Conclusion.** There is a holomorphic arc through $E$ with derivative $e$, all of whose sufficiently small noncentral members are slope-stable for the original polarization. Their Chern characters are unchanged. For the sums considered here they are hyperholomorphic by [Verbitsky, Theorem 2.5](https://arxiv.org/pdf/alg-geom/9307008#page=9).

## Why the quadratic condition integrates here

We give the flat-torus argument explicitly. The model is the two-differential argument of [Meazzini and Onorati, §4.2](https://arxiv.org/pdf/2204.04075), whose setup there uses an irreducible holomorphic symplectic manifold.

Use a parallel unitary coframe and write $\epsilon_i$ for wedging with the $i$th barred one-form. Let $S$ be the real standard skew orthogonal matrix of the second quaternionic structure in this frame. On endomorphism-valued barred forms set

$$
d=\sum_i\epsilon_i\nabla_{\bar i},\qquad
\delta=\sum_{i,j}\epsilon_i S_{ij}\nabla_j.
$$

Both are derivations. The curvature has only mixed part $C_{ij}=[\nabla_i,\nabla_{\bar j}]$. Invariance under the second structure gives $S C S^t=-C^t$ by evaluating on a holomorphic and an antiholomorphic vector. Transposes here act on coordinate indices only. In particular $\mathrm{tr}_{\rm coord} C=0$ and $SC$ is symmetric. Hence $d^2=\delta^2=\{d,\delta\}=0$. Also $\{d,\delta^*\}=0$ by skew symmetry and commuting barred derivatives, and similarly $\{\delta,d^*\}=0$. The two Laplacians coincide. Indeed their rough terms are $-\sum_i\nabla_i\nabla_{\bar i}$ and $-\sum_i\nabla_{\bar i}\nabla_i$. Their respective coefficients of $\epsilon_i\epsilon_j^*$ are $C_{ji}$ and $-(SCS^t)_{ij}$. These computations use flatness of the torus coframe, with no assumption of flat bundle curvature.

Let $G$ be the common Green operator and $H$ the harmonic projection. Represent $e$ harmonically. Solve

$$
a=t e-d^*G(a\wedge a)
$$

near zero by the analytic implicit function theorem in a Sobolev algebra of order greater than half the real dimension plus one. The operator $d^*G$ gains a derivative, so the solution bootstraps to smooth forms. It is $\delta$-closed by the convergent recursion. The correction $a-te$ is orthogonal to harmonic forms, hence $\delta$-exact by Hodge decomposition. By the derivation rule $H(a\wedge a)=t^2 H(e\wedge e)=0$ from condition 1. For $b=da+a\wedge a$, the Hodge decomposition now gives

$$
b=d^*G\,d(a\wedge a)=d^*G(b\wedge a-a\wedge b).
$$

The right side has norm bounded by a fixed constant times $\|a\|\|b\|$ at one lower Sobolev order. Thus $b=0$ for small $t$. This proves integrability with the specified derivative.

## Why the resulting arc is stable

Keep the initial Hermitian metric and let $\nabla_t$ be its Chern connection for $\bar\partial_E+a(t)$. The mean curvature satisfies $\|\Lambda F_t\|_\infty=O(|t|^2)$. Initially it is zero. The linear terms from $te-\bar t e^*$ vanish under contraction by the Kähler identities and $d^* e=0$.

Suppose there are destabilizing saturated subsheaves along $t\to0$, $t\ne0$. Pass to a subsequence of fixed proper positive rank. Write $p_t$ for their orthogonal projections away from the singular sets. The subbundle degree formula gives

$$
\|\nabla_t p_t\|_{L^2}=O(|t|).
$$

Here is a way to justify the estimate without any uniform regularity assumption on the subsheaves. Choose a smooth complete-intersection curve cut by high multiples of the polarization. Almost every translate avoids the exceptional locus of codimension at least two. On each such curve the degree is nonnegative, computed from the determinant class. The Chern–Weil formula bounds the squared norm of the second fundamental form by the integrated curvature trace on the subbundle. Integrate over translations with Haar measure. On the flat torus the average integration current of the translates is the invariant representative of a positive multiple of $\omega^{n-1}$, where $n$ is the complex dimension. This turns the curvature integral into a fixed multiple of the mean-curvature integral. The nonnegative second fundamental form term averages to a positive multiple of its ambient squared norm by the same identity applied to its Hermitian square, using Tonelli. The derivative of an orthogonal holomorphic subbundle projection consists of that form and its adjoint. The bounded projections extend in $W^{1,2}$ across the exceptional locus. For instance, cut off across the smooth strata of real codimension at least four, starting away from the lower strata. Tubular cutoffs have vanishing gradient cost, and the argument repeats on the lower strata.

Since $\nabla_t-\nabla_0=O(|t|)$, the same derivative estimate holds for $\nabla_0$. Project $p_t$ in $L^2$ onto the finite-dimensional parallel endomorphisms, obtaining $q_t$. The spectral gap gives $p_t-q_t=O(|t|)$ in $W^{1,2}$. Along a subsequence $q_t$ converges smoothly to a parallel orthogonal projection $q$ of the same rank, by strong $L^2$ convergence and boundedness of $p_t$. Such a projection amounts to subspaces $W_i\subset V_i$ since distinct line factors admit no parallel isomorphism.

Holomorphicity gives $(1-p_t)(d p_t+[a(t),p_t])p_t=0$. Divide by $t$ and pass to a weak limit of $(p_t-q_t)/t$ in $W^{1,2}$, denoted $u$. Testing against smooth forms is legitimate because the bounded projection factors converge strongly in $L^2$ and the derivatives divided by $t$ are bounded in $L^2$. The resulting equation is

$$
(1-q)e q=-d((1-q)u q).
$$

The left side is harmonic since $q$ is parallel. It must vanish, contradicting condition 2. This proves stability.

## Positive control and limitation

On an abelian surface choose an integral anti-self-dual line $L$ of square $-2$, for instance the difference of the two degree-one coordinate classes on $E_i^2$. For $L\oplus L^{-1}$ the opposite arrow spaces have dimension four by the index theorem and Riemann–Roch. Choose nonzero elements annihilating one another under the Serre pairing. The two diagonal products vanish by graded trace symmetry and both directions are present. With multiplicities one this passes both tests. Pullback along one quaternionic projection gives the corresponding control on the product by Künneth and the same proof. Its second Chern class is semidefinite. This control does not realize any of the indefinite target spectra.
