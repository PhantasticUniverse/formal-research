# Rank-nine Kuga–Satake classes · Track 9

Xavier Butler · 31 December 2026 · AI-assisted research notes

**Open problem.** We have no stable seed for the exceptional quartic on the abelian sixteenfold, and no construction of the mixed correspondence at a very general rank-nine period. The results below distinguish calculations, geometric arguments and missing hypotheses. They are not a formal proof of the Hodge conjecture.

## Where to start

* [Two Wick constructions and conditional transport](SEEDS.md). The 31-dimensional construction has no cross-block first extensions. A different finite sum admits a connected graph of nonzero first extensions and the same exponential character up to scale. Solving the simultaneous obstruction equations and obtaining stability remain open.
* [Sufficient smoothing test](SMOOTHING.md). A solution of the simultaneous quadratic equations with no proper invariant family of subspaces would give a stable deformation. The proof includes the analytic stability step and a semidefinite control.
* [Cap-action minimum and equality case](RESPONSE.md). The minimum is 426 under the stated symmetry hypotheses and normalization. It is 453 when the degree-six term vanishes. The proof uses low-degree equations and seven explicit rational contradictions, with no genericity inference from a sample.
* [Mixed bivector obstruction](MIXED.md). For the calibrated mixed tensor, the full trace-free response needs at least 270 dimensions. With enlarged symmetry and a nonzero pure abelian quartic it needs at least 353. A response rank need not exhaust the actual self-Ext group.

The computations rework the campaign's rank-zero, Cayley-cycle, twistor and bivector investigations. They use a common integral model and independent coefficient checks. No appeal to [Perry's preprint](https://arxiv.org/abs/2604.00511) or to an additional deformation preprint is needed for these finite results.

## Stabilizer of the pencil

Use the skew matrices of [SEEDS.md](SEEDS.md) and set $c_a=\sum M_j^2-J^2-K^2$, $\theta=I$, $F=c_a-\theta^2$. Relative to $\theta$, the nine endomorphisms $-I M_j,-I J,-I K$ anticommute and have squares $+1$ seven times and $-1$ twice. Their pair products act on the nine forms by the orthogonal algebra and preserve $\theta$. The right quaternionic units commute with these generators and preserve all ten forms.

Over $\mathbf C$, endomorphisms split under $\mathrm{Spin}(9)\times\mathrm{SL}_2$ into ten inequivalent summands. They are the products of $k=0,\ldots,4$ distinct Clifford generators, tensored with either the scalar or trace-free endomorphisms of the multiplicity space. Indeed the Clifford monomials transform as the exterior powers of the nine-vector. These are irreducible in the indicated range, and their dimensions sum to 256 before tensoring. Multiplication by a right imaginary unit gives a representative in the second column.

[pencil.py](pencil.py) acts on $c_a,\theta^2$ with one representative per summand. The kernel is a submodule, so each test decides the whole summand.

| Clifford degree | Scalar | Trace-free |
|---|---|---|
| 0 | independent | both zero |
| 1 | equal and nonzero | only first nonzero |
| 2 | both zero | independent |
| 3 | only first nonzero | independent |
| 4 | independent | only first nonzero |

For finite $t$ the infinitesimal stabilizer of $c_a+t\theta^2$ has dimension $36+3=39$, except at $t=-1$ where it gains nine dimensions. The new generators and the original pair products realize $\mathfrak{so}(3,7)$ on the ten forms. Their compact part consists of the rotations of the positive triple and the seven negative directions. The remaining 21 generators exchange signs in the quadratic form. The three commuting right units give the additional $\mathfrak{su}(2)$. This concerns the Lie algebra, without a claim about disconnected stabilizers.

## Signs and effectivity

[bridge.py](bridge.py) verifies the frame change coefficient by coefficient. [response.py](response.py) checks annihilating polynomials and traces in integer arithmetic. The eigenvalues of $-F(q)$ relative to $\theta^2$ are as follows, with multiplicities in parentheses.

| $q$ | Spectrum |
|---|---|
| 2 | −1 (28), 1 (56), 3 (35), 19 (1) |
| 4 | −3 (10), −1 (24), 1 (36), 3 (40), 5 (9), 21 (1) |
| 7 | −4 (21), 0 (35), 4 (63), 24 (1) |

In this convention the pencil has matrix $(t+1)\,\mathrm{Id}-H_7$. The $t=3$ member is indefinite in both orientations. At $t=-5$ **the negative** of the pencil member is positive semidefinite, with kernel dimension 21. Semidefiniteness alone is a necessary test. On the Gaussian product the [five-plane construction](CONE.md) proves that the two boundary classes $-T_{-5}$ and $T_{23}$ are effective with rational coefficients as codimension-two classes, where $T_t=c_a+t\theta^2$. It gives the exact effective intervals on this split pencil. The $t=3$ rank minimizer is excluded. The surface interpretation requires a separate dual identification.

## Signed cycles at the split point

Write $S=E_i^2$, so the split torus is $S^8$. Let $P_m$ be the point class pulled from slot $m$. For $g$ a right imaginary unit or its negative let $\Gamma^{mn}_g$ impose $x_n=gx_m$. If $p=(m,n)$, set $D_p(s)$ equal to the pullback of the product polarization along $-sI x_m-x_n$, $s=\pm1$. Each $m_a$ gives a perfect matching $\mathcal M_a$ by its nonzero upper entries. Write $\epsilon_a(p)$ for that entry. The identity checked by [torus.py](torus.py) is

$$
2F=72\sum_m P_m-2\sum_{m<n,g}[\Gamma^{mn}_g]
+\sum_a\sum_{p<q\in\mathcal M_a}\epsilon_a(p)\epsilon_a(q)
\sum_{s,t=\pm1}st\,D_p(s)D_q(t).
$$

The matching pairs cover 14 four-slot sets, each three-slot set occurring exactly once among those 14. A divisor splits into two elliptic-coordinate kernels. Disjoint pairs give four products with connected fibers, since each defining map has an identity block on a separate slot. This gives $8+168+672=848$ signed terms with repetition. No positivity or transport follows.

## Support after puncturing

The coordinate argument is inspired by the circulated draft *The critical rate for a Hodge class*, pp. 13–14. Here it applies to **one specified quartic**. Puncture each elliptic factor at the origin. A further deletion pulled back from a subset of coordinates kills $F(q)$ for $q=2,4,7$ only if at least 15 coordinates are used. Fifteen suffice in the chosen split frame.

Indeed terms using both letters of one elliptic factor die after puncturing. Among the remaining terms, the counts are 256, 424 and 616 respectively. The coefficient check finds all 120 holomorphic pairs with a disjoint antiholomorphic pair for each $q$. If two coordinates remain untouched, fix their holomorphic letters in such a term. Project on the untouched factors to its precise Künneth word. The result on the selected factors is a nonzero purely antiholomorphic form, or a nonzero constant. Distinct words there are linearly independent. Such a class survives restriction to every dense open of those factors, since the kernel on a smooth projective compactification has positive indices in both Hodge degrees by localization and resolution.

Conversely every surviving word uses at least three selected slots among any fifteen. Two of these have opposite types. On each selected pair remove the diagonal and the graph of multiplication by $i$. Their mixed classes span the two opposite-type lines over $\mathbf C$ because $i$ acts with distinct eigenvalues. Their unmixed terms were killed by puncturing. This kills every word. One can remove the full inverse images under the sign quotients, using a product of pair equations. This result is specific to the marked split torus and does not require a $p$-adic estimate.

## Reproduction

Use Python 3.10 or later with NumPy. Run here with assertions enabled.

~~~sh
export PYTHONDONTWRITEBYTECODE=1
python3 torus.py
python3 pencil.py
python3 response.py
python3 bridge.py
python3 mixed.py
python3 cone.py
~~~

The exterior ranks use nonzero minors modulo 1009 for lower bounds. Upper bounds come from explicit kernels, dimensions or identities. Inconsistent contraction systems use exact rational arithmetic. The programs do not verify analytic existence or stability.

For an optional floating-point diagnostic run `python3 theta.py`. It evaluates truncated second-order theta sums at two fixed points of the family with diagonal blocks $t\,\mathrm{Id}$ and off-diagonal blocks $-U,U$ for skew $U$. The first uses the octonion slice $U=\sum u_a m_a$ in Fano ordering and $t^2=\sum u_a^2-1$. The second uses a general skew sample at the same $t$. The code forms two blocks of four one-dimensional sums and multiplies them. Interchanging the two eight-dimensional coordinates with a sign preserves the quadratic form. The resulting symmetry permits at most $256\cdot257/2=32896$ exact values before further identifications.

| Decimal places for binning up to sign | Octonion sample | General skew sample |
|---:|---:|---:|
| 8 | 31,727 | 32,896 |
| 9 | 31,757 | 32,896 |
| 10 | 31,765 | 32,896 |

The counts are sample and precision dependent. They are not certified theta identities. No conclusion about generic separation is drawn.
