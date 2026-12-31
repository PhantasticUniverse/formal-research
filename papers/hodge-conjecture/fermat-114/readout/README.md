# A one-form test and a sparse readout for the mixed Fermat-114 construction

This note extends [the mixed divisor and resolution](https://github.com/PhantasticUniverse/formal-research/tree/35379283154ce61d8c55dd350fd379d3c07580a5/papers/hodge-conjecture/fermat-114/mixed), [the line curve](https://github.com/PhantasticUniverse/formal-research/tree/35379283154ce61d8c55dd350fd379d3c07580a5/papers/hodge-conjecture/fermat-114/pencil), and [the signed join](https://github.com/PhantasticUniverse/formal-research/tree/35379283154ce61d8c55dd350fd379d3c07580a5/papers/hodge-conjecture/fermat-114/join) by Xavier Butler and collaborators. TBI's [Gysin/cup driver, parts T–H](https://github.com/theblobinc/Witness-State-Theory/blob/f394dec703d75be20facb46b1a8c7f423fccf330/labs/wst-hodge-lab/src/f114_gysin_cup_driver.py) computes the predicted mixed table and checks the specified Pham profile. Here the input is **an arbitrary rational algebraic correspondence**. SEGFAULT's exact WASM solver was used for reconstruction and checked independently.

**Main use.** Test a proposed surface in $X_1\times C_2$ on one explicit holomorphic differential. This option bypasses the first resolution. For a divisor on the two curves, two raw product intersections suffice for a quick positive test. Thirty-seven suffice to recover the entire coupled coefficient including its phase. No new cycle or independent geometric measurement is claimed. All statements use the indicated classical Fermat character decomposition and the maps specified below.

For the specific marked family see the [theta construction](THETA.md), the [trace equation](../centres/TRACE.md) and the [opposite-degree bound](BOUND.md). The readout below also works for candidate divisors obtained by other means.

**One rotated template.** For TBI’s profile under an unknown rotation, nonzero scale and constant offset, [four fixed diagonal readings](DIAGONAL.md) recover the parameters, or seven correct one bad reading. This is a calibration test. General mixtures still need the broader readout.

## 1. Only two orbits survive

Write $d=114$, $U=(\mathbf Z/d)^\times$, $K=\mathbf Q(\zeta_d)$ and
$$
 a=(1,25,43,57,102),\qquad b=(39,63,68,80,92).
$$
Let $P_i$ project to **all** kernel invariants on the two Fermat threefolds $X_i$. Take the $H^3\otimes H^3$ component of any rational Hodge class of type $(3,3)$ in those invariants. In the pushforward labels used in the signed join its possible nonzero entries are exactly among
$$
 (k,l)=(u,u)\quad (u\in U),\qquad (k,l)=(3u,18u)\quad (u\in U),
$$
of sizes 36 and 18. In particular the extra orbit always has $l=6k$.

Indeed the allowable single labels have respective sizes 54 and 110 by excluding words with a zero entry. On each pair the necessary and sufficient Hodge condition for the entire rational orbit is
$$
 \sum_i [vka_i]_d+\sum_j[vlb_j]_d=5d\quad\text{for every }v\in U.
$$
This follows from the Fermat age formula and coefficient conjugation of the eigenspace projectors on a rational vector. Reversing both character conventions has no effect. The [finite check](mixed_probe.py) exhausts all 5,940 pairs. Each orbit space is rational by summing conjugate character projectors and is wholly of type $(3,3)$. The test uses rational coefficients of the class, with no condition on the field of definition of the cycle.

## 2. One explicit differential suffices for nonvanishing

Use the genus-334 curve $C_2$ and line cylinder $\Psi_2$ of the pencil calculation. In the notation of [FORMS.md](https://github.com/PhantasticUniverse/formal-research/blob/35379283154ce61d8c55dd350fd379d3c07580a5/papers/hodge-conjecture/fermat-114/pencil/FORMS.md) take
$$
 D=-(2v+1)(v^2-2v-1),\quad P=v^3+9v^2+6v+1,\quad q^{114}=-vD^8/P^9,
$$
$$
 \omega=(1-3v^2+4v^3)D^6P^{-8}q^{-97}\,dv .
$$
Take any rational algebraic surface $\Gamma$ on $X_1\times C_2$ and let
$$
 L_\Gamma(\eta)=(\mathrm{pr}_1)_*([\Gamma]\smile\mathrm{pr}_2^*\eta).
$$
Project $[\Gamma]$ to the $H^3\otimes H^1$ summand and apply $P_1\otimes\Psi_2$ to give $M$. The coupled orbit of $M$ is nonzero **if and only if**
$$
                         P_1 L_\Gamma(\omega)\ne 0 .
$$

Here is the reason. The pullback deck exponent of $\omega$ is $17$, and $b=-17h$ for the pencil's $h=(-9,3,-4,2,8)$. By the rank-one adjacency $-5$ calculation and the transpose identity in [CYLINDER.md, §§4–5](https://github.com/PhantasticUniverse/formal-research/blob/35379283154ce61d8c55dd350fd379d3c07580a5/papers/hodge-conjecture/fermat-114/pencil/cylinder/CYLINDER.md), $\omega$ is a nonzero multiple of $\Psi_2^t\eta$ for any generator $\eta$ of the **pullback** $-b$ line of $H^3(X_2)$. Its age is two. Contraction of $M$ against $\eta$ in the second factor gives the displayed test, up to that nonzero scalar, by adjunction. The unique second pullback label pairing against $-b$ is $b$. Section 1 forces first pullback label $a$, hence type $(2,1)$ in $X_1$. Every nonzero rational coupled tensor has nonzero component on that pair since all 36 lines form a single orbit. The extra 18 lines do not enter. This test needs no normalization of $\omega$ against integral loops. It gives nonvanishing only.

Thus a family of curves on $X_1$ parametrized by $C_2$ can be tested directly without constructing $C_1$. A whole complete intersection of two divisors on $X_1\times C_2$ gives zero, since $H^1(X_1)=0$ leaves no odd cross component in the divisor classes. Individual components need separate testing.

For a rational divisor $Z$ on the proposed $C_1\times C_2$, set $[\Gamma]=(\Psi_1\otimes1)[Z]$ on the mixed component. Then test
$$
                 \Psi_1\sum_i n_i(f_i)_*g_i^*\omega\ne0
$$
on the normalizations of the components with coefficients $n_i$ and projections $f_i,g_i$ to $C_1,C_2$ respectively. Fibre components give zero. On a component supported over a single first centre of genus $g$, nonvanishing forces $g\ge18$. Indeed the map $P_1 L_\Gamma\Psi_2^t$ has rank 36 on the unit packet once it is nonzero there, since each of its 36 columns hits its own distinct line by Section 1. It factors through that centre's $H^1$. In particular the resolution with the assumed first splitting must contain at least one such centre. One can also see this by decomposing the nonzero projector to the first unit packet through the individual centres and applying the same argument to endomorphisms of the first packet. For that last assertion the relevant age criterion is equality of the two first-packet ages under all unit translations, equivalent to the unit-pair condition of Section 1 since $a,b$ have complementary age at every unit.

## 3. Two raw intersections for the first positive test

Let $c(p,q)=Z\cdot(U_p\boxtimes V_q)$ with $U_p,V_q$ as in the mixed note. Equivalently for a direct $\Gamma$ use $\Gamma\cdot(P_1\mathrm{PD}(A^p\delta_1)\boxtimes V_q)$, with $A=g_0$ on $X_1$. This agrees by the even shifts and adjunction. Pairing a $(k,l)$ component of $M$ with the rotated Pham product contributes a factor $\zeta^{-kp-lq}$. Consequently
$$
       c(p,q)=f(p+q)+g(p+6q),
$$
where $f$ has precisely the allowed unit frequencies and $g$ has frequencies in $3U$, of order 38. The two terms concern rational trace orbits. For the divisor case this proves
$$
 \boxed{Z\cdot\mathcal D_r=114\,[c(r+76,0)-c(r+38,0)]}.
$$
In fact each of the 114 differences in the defining sum for $\mathcal D_r$ equals the displayed difference since $p+q$ is fixed and changing $p$ by 38 kills the extra orbit. In particular any nonzero difference certifies nonvanishing. For the marked control $Z=\mathcal D_0$ the two entries are $-42m,42m$, giving $-9576m$ with the stated sign. For integral $Z$ on the curves the pairings with each $\mathcal D_r$ are divisible by 114 under the integral cylinder assumptions.

This identity is **after testing against rational Hodge classes**. Individual $U_p,V_q$ are degree-one cohomology classes. Their external products need not be divisor classes separately. The averaging in the construction of the mixed divisor still matters.

## 4. Thirty-seven raw intersections recover the full marked coefficient

Choose $Y_q=c(-6q,q)$ for $0\le q\le36$. All entries from the extra orbit are now the same constant $g(0)$. Thus $Y_q-Y_0$ detects the unit part, and all 37 values equal one another exactly when that part vanishes. Indeed the functions of $q$ involved are the constant and the 36 distinct unit frequencies multiplied by $-5$, which permutes the units. Their first 37 evaluation rows are invertible by Vandermonde. In the raw model without additional assumptions 37 is minimal for universal detection by fixed raw product measurements. The unit summand spans 36 rational dimensions and every raw measurement has a nonzero restriction to the extra orbit by perfect pairing on each opposite pair and the nonzero Pham components. The output must retain dimension 36 even after quotienting out the image of the extra summand. This is a lower bound for arbitrary input Hodge tensors in this model, with no restriction to a narrower family of effective divisors.

For exact readout let
$$
 G(k)=\mathrm{Tr}_{K/\mathbf Q}\bigg(\zeta^k\prod_{t\in(a,b)}(1-\zeta^t)\bigg),
 \qquad H(k)=G(k)-2G(k+19).
$$
Write the coupled part of $M$ uniquely as $d^8\sum_{j=0}^{35}\lambda_j(s_j-2s_{j+19})$, using $1-2\zeta^{19}=-\gamma\ne0$. The negative source Gram of [JOIN.md §4](https://github.com/PhantasticUniverse/formal-research/blob/35379283154ce61d8c55dd350fd379d3c07580a5/papers/hodge-conjecture/fermat-114/join/period/JOIN.md) gives $f(p+q)=-\sum_j\lambda_jH(j-p-q)$. Solve
$$
 Y_q-Y_0=\sum_{j=0}^{35}(H(j)-H(j+5q))\lambda_j,\quad 1\le q\le36 .
$$
The sorted projected join is $d^9\sum_j\lambda_j(t_j-2t_{j+19})$. The same coefficients survive the rescaled ordered transfers in the respective marked bases. If $L=\sum_j\lambda_j\zeta^j\ne0$, multiplying by $(d^9 L)^{-1}$ via the first coordinate rotation recovers the exact marking on that projected packet. Nonvanishing alone does not give that particular profile. For the $\mathcal D_0$ control the reconstruction gives $\lambda_0=m/19$, other coefficients zero, so the multiplier is $6md^8$ as required.

## Replay

Run `python3 -BS mixed_probe.py` with Python 3.10 or newer. Optionally pass `--suite PATH` to the extracted SEGFAULT v3.1.0 directory for a second solve in WASM, and `--peer PATH` to the Fermat-114 directory for comparison with the 114-entry table, all Gram slots and the differential polynomial. [Standalone output](standalone.log) and [cross-checks](check.log) include the extra orbit alone and a mixed combination of all 36 translates with extra contamination. To read a proposed witness use `--read FILE` with 37 whitespace-separated exact integers or fractions in the order above. The program checks the arithmetic, without verifying the provenance of those intersections.

The missing datum remains a concrete independent $\Gamma$ or $Z$ with a verified nonzero test. None of these comparisons establishes universal proper support.

## 5. Certified normalization and an optional independent check

For nonzero readout the [normalizer](normalize.py) computes the 36 rational coefficients of the first-slot rotation polynomial from the preceding section. It solves the 36 trace equations against $w_\beta\zeta^k$ using exact elimination, then checks the product is one by long division modulo $\Phi_{114}(X)=\Phi_{19}(-X^3)/\Phi_{19}(-X)$. The [tests](normalize.log) include input involving every basis vector, rejection of the zero vector and recovery of $1/(6d^8)$ on the unit-degree control.

The 37 fitted rows determine a formal answer for arbitrary rational input. They cannot authenticate themselves. For an independent check hold out the 37 rows $Y_{q+57}$, $0\le q\le36$. They must equal $2g(0)-Y_q$ since every primitive frequency is odd. Use `python3 -BS normalize.py --read FILE --held FILE2` for this extra check before normalization, or omit `--held FILE2` if the additional measurements are unavailable. A passing comparison is necessary for honest inputs and does not verify their geometric origin.

## Optional WASM replay

The extra [solver comparison](check.log) used SEGFAULT's supplied Lean-to-WASM suite, version 3.1.0. Run from this directory with `python3 -BS mixed_probe.py --peer .. --suite /path/to/lean_to_wasm_hypergraph_suite`. The two program SHA-256 digests in layer order were

~~~text
5e76f94ff15a5c951afc28aa05dac42df6c3a697d85031d99e85fa4d4ee018ff
759ceacf67306276b71ed802ae7d2e730ff59a0dea145232f6f8de6251020238
~~~

The default replay uses independent rational elimination. Neither version accepts a solver's success flag alone. The optional replay needs the separate suite. No third-party WASM binaries are bundled.
