# Right Half-Plane Convergence of Hasse–Weil L-Series for Elliptic Curves over Number Fields (`WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R2.H1`)

## Summary

We present a complete, self-contained, machine-verified Lean 4 proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R2.H1`, a reduction leaf of the Weak Birch and Swinnerton-Dyer (BSD) Conjecture over arbitrary number fields (`100/100` Millennium Prize problem).

**Theorem (`OMA.solution`).** For every number field $K$ and every elliptic curve $E / K$ given by an affine Weierstrass model `WeierstrassCurve.Affine K` with `[E.IsElliptic]`, there exists a natural number $k \in \mathbb{N}$ such that the Hasse–Weil Dirichlet series of $E$ is absolutely summable at $s = k$:
$$\exists k \in \mathbb{N}, \quad \mathrm{LSeriesSummable}\!\left(n \mapsto (E.\mathrm{LFunction}\ n : \mathbb{C}),\; (k : \mathbb{C})\right).$$

Specifically, we prove that $k = d + 4$, where $d = [K : \mathbb{Q}] = \mathrm{Module.finrank}\ \mathbb{Q}\ K$, always lies strictly inside the half-plane of absolute convergence of $L(E/K, s)$ (and in our companion proof `#220620`, we sharpen this to the degree-independent abscissa bound $\sigma_a \le 3$). Crucially, these elementary proofs require **no Hasse's bound** ($|a_v| \le 2 \sqrt{q_v}$): the trivial affine point-counting bound $1 \le \#E(\mathbb{F}_{q_v}) \le 2 q_v + 1$ already yields $|a_v| \le q_v$, which suffices to establish absolute convergence without the machinery of Hasse's theorem.

*Context & Upstream Comparison:* The upstream repository already contains a stronger 7,714-line formalization (`WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H1`) proving absolute convergence for $\mathrm{Re}(s) > 3/2$ via Hasse's bound. Accordingly, `#220513` (`823` lines) and `#220620` (`951` lines) are positioned as independent, elementary alternative proofs achieving their convergence targets in roughly one-eighth the source lines without Hasse's bound.

---

## Proof Architecture

The proof is organized into two independent parts compiled into a single self-contained Lean 4 file (`WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R2.H1.lean`):

### Part 1: Elementary Local Euler Factor Bounds (`localEulerFactor_bounds`)

Let $R$ be any discrete valuation ring with finite residue field $k_v$ of cardinality $q = |k_v| \ge 2$, and let $W$ be a Weierstrass curve over $\mathrm{Frac}(R)$.

1. **Affine Point-Counting Bound (`weierstrass_point_card_bounds`):**
   Over any finite field $F$, for each $x \in F$ the affine Weierstrass equation $y^2 + (a_1 x + a_3) y - (x^3 + a_2 x^2 + a_4 x + a_6) = 0$ is a monic quadratic polynomial $P_x(Y) \in F[Y]$ of degree $2$, hence has at most $2$ roots in $F$. Injecting `W.Point` into `Option (Σ x : F, {y : F // (P x).eval y = 0})` (sending the point at infinity `.zero` to `none`) yields
   $$1 \le \#W(F) \le 2|F| + 1.$$

2. **Unified Quadratic Local Polynomial & Power-Series Inverse Recurrence (`invOfUnit_quadratic_coeff_bound`):**
   In all four reduction cases of `WeierstrassCurve.localPolynomial R W` (good reduction $1 - a_v T + q T^2$, split multiplicative $1 - T$, non-split multiplicative $1 + T$, and additive $1$), the local polynomial takes the unified form
   $$P_v(T) = 1 - a T + b T^2 \in \mathbb{Z}[T], \qquad |a| \le q,\quad |b| \le q.$$
   For good reduction, $a = q + 1 - \#\widetilde{W}(k_v)$ satisfies $|a| \le q$ directly from $1 \le \#\widetilde{W}(k_v) \le 2q + 1$, and $b = q$.
   Let $S(T) = P_v(T)^{-1} = \sum_{r \ge 0} c_r T^r \in \mathbb{Z}[\![T]\!]$. From $P_v(T) S(T) = 1$, we extract the linear recurrence
   $$c_0 = 1, \qquad c_1 = a, \qquad c_{r+2} = a c_{r+1} - b c_r \quad (r \ge 0).$$
   By strong induction on $r$,
   $$|c_{r+2}| \le q (2q)^{r+1} + q (2q)^r = (2q^2 + q)(2q)^r \le 4 q^2 (2q)^r = (2q)^{r+2},$$
   so $|c_r| \le (2q)^r$ for all $r \ge 0$.

3. **Local Euler Factor Support & Growth (`localEulerFactor_bounds`):**
   Evaluating `WeierstrassCurve.localEulerFactor R W` via `ArithmeticFunction.ofPowerSeries_apply_pow` and `ArithmeticFunction.ofPowerSeries_apply` gives:
   - $L_v(0) = 0$ and $L_v(1) = 1$;
   - $L_v(m) \ne 0 \implies \exists r \in \mathbb{N},\; m = q^r$;
   - For $m = q^r$, since $q \ge 2$ implies $2q \le q^2$,
     $$|L_v(q^r)| = |c_r| \le (2q)^r \le (q^2)^r = (q^r)^2 = m^2.$$
   Hence $|L_v(m)| \le m^2$ for every $m \in \mathbb{N}$.

### Part 2: Global Number-Field Euler Product & L-Series Summability (`lseries_summable_of_local_bounds`)

Let $K$ be a number field of degree $d = [K : \mathbb{Q}]$, with ring of integers $\mathcal{O}_K$.

1. **Adic Residue Fields & Ideal Norms:**
   For every finite place $v \in \mathrm{HeightOneSpectrum}(\mathcal{O}_K)$, we establish that the residue field of `adicCompletionIntegers K v` is finite (`finite_residueField_adicCompletionIntegers`) and has cardinality equal to the absolute ideal norm $\mathrm{absNorm}(v.\mathrm{asIdeal})$ (`card_residueField_adicCompletionIntegers`), which is a prime power $p^{f_v}$ (`isPrimePow_absNorm_heightOne`).

2. **Finiteness & Splitting Degree Bound:**
   For every $N \in \mathbb{N}$, only finitely many places $v$ satisfy $\mathrm{absNorm}(v) \le N$ (`finite_heightOne_absNorm_le`), and for each rational prime $p$, the number of places $v$ above $p$ (i.e., $p \mid \mathrm{absNorm}(v)$) is at most $d = [K : \mathbb{Q}]$ (`card_heightOne_dvd_absNorm_le`).

3. **Dirichlet Convolution & Multiplicativity Bound:**
   For any prime power $p^e$ ($e \ge 1$), the Dirichlet convolution of at most $d$ local factors $g_v$, each supported on powers of $p$ with $|g_v(m)| \le m^2$, satisfies (`abs_finset_prod_primePow_le`):
   $$\left|\left(\prod_{v \mid p} g_v\right)(p^e)\right| \le (e + 1)^d (p^e)^2 \le (p^e)^{d+2},$$
   using the elementary inequality $e + 1 \le p^e$ for every prime $p$ and $e \ge 1$ (`add_one_le_prime_pow`).
   Because each local factor is multiplicative (`isMultiplicative_ofPowerSeries_of_isPrimePow`) and the global Euler product `ArithmeticFunction.eulerProduct` agrees at each $n \ge 1$ with the finite product over places $v$ with $\mathrm{absNorm}(v) \le n$, multiplicativity across prime-power divisors of $n$ (`abs_of_isMultiplicative_of_primePow_le`) yields the global coefficient bound
   $$|E.\mathrm{LFunction}(n)| \le n^{d+2} \qquad (\forall n \ge 1).$$

4. **Absolute Convergence at $k = d + 4$ (`lseries_summable_of_local_bounds`):**
   Setting $k = d + 4$, every term for $n \ge 1$ satisfies
   $$\left\|\frac{E.\mathrm{LFunction}(n)}{n^{d+4}}\right\| \le \frac{n^{d+2}}{n^{d+4}} = \frac{1}{n^2}.$$
   Since $\sum_{n \ge 1} n^{-2} < \infty$ (`Real.summable_one_div_nat_pow`), the comparison test yields `LSeriesSummable (fun n ↦ (E.LFunction n : ℂ)) ((d + 4 : ℕ) : ℂ)`.

---

## Verification Metrics

| Metric | Mission #9 (`R3.H1.R1.H2.R2.H1`) | Mission #11 (`R3.H1.R1.H2.R1.H2.R1.H1`) |
| :--- | :--- | :--- |
| **Target ID** | `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R2.H1` | `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H2.R1.H1` |
| **Upstream PR** | [#220513](https://github.com/lefttosolve2/open-math-agents/pull/220513) | [#220620](https://github.com/lefttosolve2/open-math-agents/pull/220620) |
| **Statement** | `∃ k : ℕ, LSeriesSummable (E.LFunction) k` | `1 < [K : ℚ] → abscissaOfAbsConv (E.LFunction) ≤ 3` |
| **File Size** | `42.35 KiB` (`43,362` bytes, `823` lines) | `50.47 KiB` (`51,677` bytes, `951` lines) |
| **Isolated Compile Time** | `6.25 s` (`lean -j 4`, Lean `v4.33.1`) | `9.06 s` (`lean -j 4`, Lean `v4.33.1`) |
| **Errors / Warnings / `sorry`** | `0` / `0` / `0` | `0` / `0` / `0` |
| **Axioms (`#print axioms OMA.solution`)** | `[propext, Classical.choice, Quot.sound]` | `[propext, Classical.choice, Quot.sound]` |
| **Linter (`tools/lint.py`)** | `{"ok": true, "errors": []}` | `{"ok": true, "errors": []}` |

---

## Extension to Degree-Independent Abscissa Bound $\sigma_a \le 3$ (`WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H2.R1.H1`)

In a companion proof (`WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R1.H2.R1.H1`), we sharpen the degree-dependent abscissa $k = d + 4$ to the **degree-independent** bound $\mathrm{abscissaOfAbsConv}(E.\mathrm{LFunction}) \le 3$ for every elliptic curve $E$ over a number field $K$, still **without** invoking Hasse's bound:

1. **Sharpened Local Recurrence (`invOfUnit_quadratic_coeff_bound_sharp`):** For $q \ge 2$ and $|a|, |b| \le q$, strong induction gives $|c_{r+1}| \le 2^r q^{r+1}$ for all $r \ge 0$.
2. **Local $s = 3$ Exponential Bound (`localEulerFactor_s3_sum_le`):** Since $2 / q^2 \le 1/2$,
   $$\sum_{m=1}^{N} \frac{|L_v(m)|}{m^3} \le 1 + \frac{1}{q^2} \sum_{r=0}^{N-1} \left(\frac{1}{2}\right)^r \le 1 + \frac{2}{q^2} \le \exp\!\left(\frac{2}{q^2}\right).$$
3. **Dirichlet Convolution Product Inequality (`sum_Icc_mul_div_cube_le`, `sum_Icc_finset_prod_div_cube_le`):** By `Finset.induction_on` and the disjointness of `Nat.divisorsAntidiagonal`, for every finite family of arithmetic functions $\{g_v\}_{v \in T}$,
   $$\sum_{n=1}^{N} \frac{|(\prod_{v \in T} g_v)(n)|}{n^3} \le \prod_{v \in T} \sum_{m=1}^{N} \frac{|g_v(m)|}{m^3}.$$
4. **Uniform Partial-Sum Bound & Abscissa (`sum_inv_absNorm_sq_le`, `abscissa_le_three_of_local_s3`):** Applying the product inequality to the finite set $S_N$ of places with $\mathrm{absNorm}(v) \le N$ yields
   $$\sum_{n=1}^{N} \frac{|E.\mathrm{LFunction}(n)|}{n^3} \le \exp\!\left(2 \sum_{v \in S_N} \frac{1}{\mathrm{absNorm}(v)^2}\right) \le \exp\!\left(2 d \sum_{n=1}^{\infty} \frac{1}{n^2}\right) < \infty,$$
   establishing `LSeriesSummable (fun n ↦ (E.LFunction n : ℂ)) 3` via `summable_of_sum_range_le` and hence `LSeries.abscissaOfAbsConv (fun n ↦ (E.LFunction n : ℂ)) ≤ 3`.

---

## References

1. B. J. Birch and H. P. F. Swinnerton-Dyer, *Notes on elliptic curves. II*, Journal für die reine und angewandte Mathematik (Crelles Journal) **218** (1965), 79–108. DOI: [10.1515/crll.1965.218.79](https://doi.org/10.1515/crll.1965.218.79).
2. J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics, vol. 106, Springer New York, 2009. ISBN 978-0-387-09493-9; DOI: [10.1007/978-0-387-09494-6](https://doi.org/10.1007/978-0-387-09494-6).

---

*AI-Assistance Disclosure: This mathematical proof architecture, Lean 4 formalization, and technical exposition were developed with AI assistance and verified mechanically by the Lean 4 kernel (`v4.33.1`) against the upstream formal statement with zero `sorry`s and standard axioms only.*
