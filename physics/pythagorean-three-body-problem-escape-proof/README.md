# A Rigorous Computer-Assisted Proof of Permanent Escape and Global Non-Collision in Burrau's Pythagorean Three-Body Problem

## Claim and Scope

`claim.json` encodes the Boolean pass/fail flag $\chi \in [1, 1]$ (`["1", "1"]` indicates that the full validated integration and terminal escape/confinement/non-collision checks all succeeded; quantitative certified bounds are printed to `stderr` and tabulated in Section 5). Together with the analytic bootstrap theorem in Section 4, this establishes that the solution of the Meissel–Burrau Pythagorean three-body initial-value problem ($G = 1$, masses $m_1 = 3$, $m_2 = 4$, $m_3 = 5$, initial positions $q_1(0) = (1, 3)$, $q_2(0) = (-2, -1)$, $q_3(0) = (1, -1)$, and zero initial velocities):

1. is **collision-free for all $t \ge 0$**,
2. satisfies $|q_1(t) - (4 q_2(t) + 5 q_3(t))/9| \to \infty$ as $t \to \infty$ (permanent escape of the lightest body $m_1$), and
3. keeps $|q_2(t) - q_3(t)|$ bounded for all $t \ge 0$ (formation of a permanent binary by $m_2$ and $m_3$).

**Prior work, scope, and trust boundary:** Jeomseon (2026, Zenodo `10.5281/zenodo.23317643`, October 12, 2026) previously presented a computer-assisted proof of the final hyperbolic–elliptic evolution of the Pythagorean three-body problem using 128-bit Lohner–QR Taylor integration to $t = 61.0055$ and Yoshida's corrected escape criterion (handling hypothetical post-escape binary collisions via Levi-Civita regularization). Additionally, four concurrent submissions on `lefttosolve2/open-math-agents` (PRs `#217947`, `#218149`, `#218722`, and `#219494`) certified the escape result earlier on Dec. 7, 2026 (prior to our PR `#221106`), including PR `#218149` using a torque argument and two submissions also claiming all-time non-collision. The present work provides an **independent computer-assisted confirmation** via a standalone single-file Python verifier (`run.py`) with two additional features: (a) a self-contained elementary Standish-type radial/energy/tidal-torque bootstrap on $[T, \infty)$, mechanized in Lean 4 (`lean/`, 2,477 lines across 6 modules) **conditionally** on the $[0, T]$ terminal enclosure certified by `run.py`, and (b) an explicit uniform lower bound $|q_3(t) - q_2(t)| > 0.001974$ for all $t \ge T$, establishing global collision-freeness directly without regularization. Note that the $[0, T]$ integration rests on standalone, AI-assisted Python interval code (`run.py`) rather than an independently exported proof certificate or an established C++ interval-ODE library such as CAPD.

---

## 1. Exact Reduction to 8D Jacobi Coordinates

At $t = 0$, the centre of mass $m_1 q_1(0) + m_2 q_2(0) + m_3 q_3(0) = (0, 0)$ and total linear momentum $m_1 \dot q_1(0) + m_2 \dot q_2(0) + m_3 \dot q_3(0) = (0, 0)$ both vanish. By Newton's third law they remain identically zero on the maximal interval of existence. Introduce the Jacobi coordinates
$$r = q_3 - q_2, \qquad R = q_1 - \frac{4 q_2 + 5 q_3}{9} = \frac{4}{3} q_1,$$
with exact inverse $q_1 = \frac{3}{4} R$, $q_2 = -\frac{1}{4} R - \frac{5}{9} r$, $q_3 = -\frac{1}{4} R + \frac{4}{9} r$. Let $M_{23} = m_2 + m_3 = 9$, $M = m_1 + m_2 + m_3 = 12$, $\mu_{23} = \frac{m_2 m_3}{M_{23}} = \frac{20}{9}$, and $\mu_1 = \frac{m_1 M_{23}}{M} = \frac{9}{4}$. The pairwise displacement vectors are
$$d_0 = q_3 - q_2 = r, \qquad d_1 = q_2 - q_1 = -R - \frac{5}{9} r, \qquad d_2 = q_3 - q_1 = -R + \frac{4}{9} r,$$
and the exact equations of motion for $x = (r_x, r_y, R_x, R_y, \dot r_x, \dot r_y, \dot R_x, \dot R_y) \in \mathbb{R}^8$ are
$$\ddot r = -9 \frac{d_0}{|d_0|^3} + 3 \left(\frac{d_1}{|d_1|^3} - \frac{d_2}{|d_2|^3}\right), \qquad \ddot R = \frac{16}{3}\frac{d_1}{|d_1|^3} + \frac{20}{3}\frac{d_2}{|d_2|^3},$$
with exact initial data $r(0) = (3, 0)$, $R(0) = (4/3, 4)$, $\dot r(0) = \dot R(0) = (0, 0)$, conserved total energy
$$E = \frac{1}{2}\mu_{23}|\dot r|^2 + \frac{1}{2}\mu_1|\dot R|^2 - \frac{20}{|d_0|} - \frac{12}{|d_1|} - \frac{15}{|d_2|} = -\frac{769}{60},$$
and conserved total angular momentum
$$L_{\mathrm{tot}} = L_{23} + L_1 = \mu_{23}(r \times \dot r) + \mu_1(R \times \dot R) = 0.$$
In `run.py`, the non-dyadic initial coordinate $R_x(0) = 4/3$ is rigorously enclosed in 256-bit `mpmath.libmp` interval arithmetic (`mpi_div`), and a startup self-test (`_verify_rational_constants`) asserts exact `fractions.Fraction` containment for every rational constant ($5/9, 4/9, 16/3, 20/3, 4/3, -769/60$) across scalar `float64` intervals, midpoint-radius pairs, and 256-bit `libmp` intervals.

---

## 2. Validated Integration on $[0, T_{\mathrm{exact}}]$

The integration advances from $t = 0$ to an exact dyadic time $T_{\mathrm{exact}} = \sum_{k=0}^{K-1} h_k$ (accumulated exactly in `fractions.Fraction`) with order $N = 28$, 256-bit centre precision, and local step-size target $\mathrm{tol} = 10^{-43}$. At each step $t_k$, the true solution is enclosed in a Lohner parallelotope
$$x(t_k) \in \hat x_k + B_k [-r_k, r_k],$$
where $\hat x_k \in \mathbb{R}^8$ is an exact 256-bit dyadic point, $B_k \in \mathbb{R}^{8\times 8}$ is an exact `float64` invertible matrix, and $r_k \in \mathbb{R}_{\ge 0}^8$.

1. **Scaled-Time Taylor A Priori Enclosure and Collision-Freeness.**
   On each step $[t_k, t_k + h]$, `jacobi_taylor_scaled_f64` works in scaled time $s = (t - t_k)/h \in [0, 1]$, computing scaled coefficients $\tilde c_k = c_k h^k$ up to degree $N = 28$ in IEEE-754 outward-rounded (`math.nextafter`) `float64` interval arithmetic. Scaling strongly mitigates floating-point overflow/underflow during close approaches along this orbit (including the near-collision encounter with certified bound $r_{23} \ge 4.10 \times 10^{-4}$ near $t \approx 15.83$). For a candidate box $Y_k \subset \mathbb{R}^8$, `jacobi_taylor_scaled_f64(Y_k, N + 1, h)` verifies $|d_p(Y_k)|^2 > 0$ for $p \in \{0, 1, 2\}$ (proving real-analyticity and zero collisions on $Y_k$) and verifies the strict inclusion
   $$P_N([0, h]; X_k) + E_{\mathrm{rem}}(Y_k) \subsetneq Y_k,$$
   where $E_{\mathrm{rem}, q} = [0, 1]\cdot \tilde c_{N+1}(Y_k)$ and $E_{\mathrm{rem}, v} = [0, 1]\cdot \frac{N+1}{h}\tilde c_{N+1}(Y_k)$. By Taylor's theorem with Lagrange remainder and a first-exit contradiction (if a solution starting in $X_k \subset \mathrm{int}(Y_k)$ first exited $\mathrm{int}(Y_k)$ at $t^* \in (t_k, t_k + h]$, then $x([t_k, t^*]) \subseteq Y_k$ would imply $x(t^*) \in P_N(t^* - t_k; X_k) + E_{\mathrm{rem}}(Y_k) \subset \mathrm{int}(Y_k)$, a contradiction; see Corliss & Rihm 1996 and Nedialkov, Jackson & Corliss 1999), every solution starting in $X_k$ exists on $[t_k, t_k + h]$, remains strictly inside $Y_k$ (hence collision-free), and satisfies $\Phi_h(x) \in P_N(h; x) + E_{\mathrm{rem}}(Y_k)$.

2. **High-Precision Centre Evaluation.**
   $P_N(h; \hat x_k)$ is evaluated in 256-bit `mpmath.libmp` interval arithmetic (`mpi_*`), producing the next dyadic centre $\hat x_{k+1}$ and a rigorous upper bound $\delta_{\mathrm{tot}}$ on the centre roundoff plus Lagrange remainder.

3. **Mean-Value Propagation and Lohner Parallelotope/QR.**
   Applying the Mean Value Theorem directly to the truncated Taylor polynomial $x \mapsto P_N(h; x)$ on $X_k$ yields
   $$\Phi_h(x) - \hat x_{k+1} \in [D_x P_N(h; X_k)]\, B_k [-r_k, r_k] + [-\delta_{\mathrm{tot}}, \delta_{\mathrm{tot}}],$$
   avoiding any separate variational remainder bound. The tangent matrix $[D_x P_N(h; X_k)]$ is enclosed by forward-mode automatic differentiation in vectorized midpoint-radius arithmetic (`jacobi_jacobian_scaled_f64`). To suppress wrapping across close approaches, $B_{k+1}$ tracks the column-normalized midpoint of $[D_x P_N]\, B_k$ and switches to column-pivoted QR whenever $\kappa(B_{\mathrm{cand}}) > 5 \times 10^3$. Every matrix inverse $B_{k+1}^{-1}$ is rigorously enclosed via the Neumann series $B^{-1} = (I - E)^{-1} R$ with $E = I - RB$ computed in outward-rounded `float64` interval arithmetic (`||E||_inf < 0.5`).

---

## 3. Midpoint-Radius Error-Bound Lemma and Portability Assumptions

**Lemma (Midpoint-Radius Primitives).** *Under IEEE-754 binary64 round-to-nearest-even arithmetic with gradual underflow ($u = 2^{-53}$, $\eta = 2^{-1074}$), assume all intermediate arrays remain finite with $|m| < 10^{290}$ and $r \ge 0$ (checked fail-closed on the completed derivative coefficient arrays in `jacobi_jacobian_scaled_f64`, as well as on all scalar/interval outputs). Let $\mathrm{U\_SAFE} = 2^{-50}$, $\mathrm{GAMMA} = 2^{-44}$, $\mathrm{R\_UP} = 1 + 2^{-44}$, and $\mathrm{TINY} = 2^{-960}$. Then:*

1. *Addition/subtraction (`mr_add`, `mr_sub`):* For $x \in [a_m - a_r, a_m + a_r]$ and $y \in [b_m - b_r, b_m + b_r]$, $m = \mathrm{fl}(a_m \pm b_m)$ satisfies $|m - (a_m \pm b_m)| \le u|m| + \eta$, and the computed radius $r = \mathrm{fl}((a_r + b_r + \mathrm{U\_SAFE}\,|m| + \mathrm{TINY}) \cdot \mathrm{R\_UP})$ satisfies $r \ge a_r + b_r + u|m| + \eta$ because each intermediate addition loses at most $u$ relative accuracy and $\mathrm{R\_UP} = 1 + 2^{-44} > (1 - u)^{-5}$ while $\mathrm{TINY} \gg \eta$. Hence $x \pm y \in [m - r, m + r]$.
2. *Scalar-vector multiplication (`mr_scale_s`, `mr_scale_exact`):* For $s \in [s_m - s_r, s_m + s_r]$ and $v \in [v_m - v_r, v_m + v_r]$, $m = \mathrm{fl}(s_m v_m)$ satisfies $|m - s_m v_m| \le u|m| + \eta$, and $|sv - s_m v_m| \le |s_m| v_r + s_r(|v_m| + v_r)$. With $\mathrm{U\_SAFE} = 2^{-50} = 8u$ and $\mathrm{R\_UP} = 1 + 2^{-44} > (1 - u)^{-8}$, the computed radius strictly dominates the exact error plus all rounding in forming $r$.
3. *Convolution dot product (`mr_conv_mat`, length $L \le 64$):* By Higham's order-independent inner-product bound (applicable to any standard summation order, including SIMD/FMA/BLAS, excluding Strassen-type fast matrix multiplication), $|\mathrm{fl}(a_m^T B_m) - a_m^T B_m| \le \gamma_L |a_m|^T |B_m| + L \eta$ where $\gamma_L = \frac{L u}{1 - L u} < 2^{-46}$ for $L \le 64$. Using $\mathrm{GAMMA} = 2^{-44} > 4 \gamma_{64}$, $\mathrm{TINY} = 2^{-960} \gg 64\eta$, and multiplying the accumulated radius by $\mathrm{R\_UP} = 1 + 2^{-44}$ strictly dominates both the dot-product rounding error and all rounding incurred while summing $|a_m|^T B_r + a_r^T(|B_m| + B_r)$.

**Portability and Trust-Base Assumptions.** The certification relies on: (i) standard IEEE-754 binary64 arithmetic with round-to-nearest-even and gradual underflow (no flush-to-zero / denormals-are-zero flags); (ii) correctly rounded elementary `+`, `-`, `*`, `/`, `sqrt` and `math.nextafter` / `numpy.nextafter`; (iii) standard IEEE-754 dot-product/GEMM accumulation in NumPy/BLAS (excluding Strassen-type fast matrix multiplication) bounded by Higham's $\gamma_L$ for $L \le 64$; (iv) fail-closed nonfinite and interval-ordering guards (`_check_iv_pair`, `_check_scalar_iv`, `_check_mpf_iv`); and (v) directed rounding in `mpmath.libmp` (`mpi_*` and `to_float(..., rnd=round_floor|round_ceiling)`).

---

## 4. Self-Contained Permanent Escape and Global Non-Collision Theorem ($t \ge T$)

Fix $r_* = 8/5 = 1.6$ and $c = \frac{5}{9} r_* = \frac{8}{9}$. Suppose at time $T = T_{\mathrm{exact}}$ our 256-bit interval enclosure verifies $-\frac{769}{60} \in E(X(T))$, $0 \in L_{\mathrm{tot}}(X(T))$, and the four inequalities:
1. $|r(T)| < r_*$, $w_0 := R_0 - c > 0$ (where $R_0 \le |R(T)|$), and $v_0 > 0$ (where $v_0 \le \dot{|R|}(T) = \frac{R(T)\cdot \dot R(T)}{|R(T)|}$);
2. $v_\infty^2 := v_0^2 - \frac{24}{w_0} > 0$ (with $v_\infty := \sqrt{v_\infty^2} > 0$);
3. $E_{23}^{\max} := -\frac{769}{60} - \frac{9}{8} v_\infty^2 + \frac{27}{w_0} < 0$ and $r_{\max} := \frac{20}{-E_{23}^{\max}} < r_*$;
4. $L_{\min} := |L_{23}(T)|_{\min} - \Delta L_{\max} > 0$, where $\Delta L_{\max} := \frac{20 r_*^2}{v_\infty}\left(\frac{1}{2 w_0^2} + \frac{c}{3 w_0^3}\right)$.

**Theorem.** *Under Conditions 1–4, the solution extends globally to all $t \ge T$ without collisions, satisfies $|R(t)| \ge R_0 + v_\infty (t - T) \to \infty$ (with $\dot R(t)$ converging to a finite limit $\dot R_\infty$ satisfying $|\dot R_\infty| \ge v_\infty > 0$), and satisfies $0 < \frac{9 L_{\min}^2}{800} < |r(t)| \le r_{\max} < r_*$ for all $t \ge T$.*

**Proof (Bootstrap on $[T, \infty)$).** Let $t_* \in (T, \infty]$ be maximal such that $|r(t)| < r_*$, $|R(t)| \ge R_0$, and $|r(t)| > 0$ hold on $[T, t_*)$. On $[T, t_*)$, the triangle inequality gives $r_{12}(t), r_{13}(t) \ge |R(t)| - c \ge w_0 > 0$, hence
$$\frac{d^2 |R|}{dt^2} \ge \frac{R \cdot \ddot R}{|R|} \ge -|\ddot R| \ge -\frac{16/3}{r_{12}^2} - \frac{20/3}{r_{13}^2} \ge -\frac{12}{(|R| - c)^2}.$$
While $\dot{|R|} > 0$, multiplying by $\dot{|R|}$ yields $\frac{d}{dt}\left(\frac{1}{2}\dot{|R|}^2 - \frac{12}{|R| - c}\right) \ge 0$. By Condition 2, $\dot{|R|}(t) \ge v_\infty > 0$ and therefore $|R(t)| \ge R_0 + v_\infty(t - T) > R_0$ on $(T, t_*)$. Note that $v_\infty$ is a certified lower bound on the radial escape speed; moreover, once $t_* = \infty$ is established below,
$$\int_T^\infty |\ddot R(t)|\,dt \le \int_T^\infty \frac{12}{(w_0 + v_\infty(t - T))^2}\,dt = \frac{12}{v_\infty w_0} < \infty,$$
so $\dot R(t)$ converges to a finite asymptotic velocity $\dot R_\infty$ with $|\dot R_\infty| \ge v_\infty > 0$.

Next, exact energy conservation $E = E_{23}(t) + \frac{9}{8}|\dot R(t)|^2 - \frac{12}{r_{12}(t)} - \frac{15}{r_{13}(t)}$ with $|\dot R| \ge \dot{|R|} \ge v_\infty$ and $r_{12}, r_{13} \ge w_0$ gives
$$E_{23}(t) = \frac{1}{2}\mu_{23}|\dot r(t)|^2 - \frac{20}{|r(t)|} \le E_{23}^{\max} < 0 \implies |r(t)| \le \frac{20}{-E_{23}^{\max}} = r_{\max} < r_*.$$

Finally, since $r \times d_1 = r \times d_2 = -r \times R$, the binary tidal torque is
$$\dot L_{23} = \mu_{23}(r \times \ddot r) = \mu_{23} m_1 (-r \times R)\left(\frac{1}{r_{12}^3} - \frac{1}{r_{13}^3}\right).$$
Because $|r_{12} - r_{13}| \le |r| < r_*$ and $r_{12}, r_{13} \ge |R| - c$, the Mean Value Theorem on $x \mapsto x^{-3}$ gives $|r_{12}^{-3} - r_{13}^{-3}| \le 3 r_* (|R| - c)^{-4}$. Since $3\mu_{23} m_1 = 20$ and $\dot{|R|} \ge v_\infty$, changing variables $u = |R(s)|$ yields
$$\int_T^t |\dot L_{23}(s)|\,ds \le \frac{20 r_*^2}{v_\infty} \int_{R_0}^\infty \frac{u}{(u - c)^4}\,du = \frac{20 r_*^2}{v_\infty}\left(\frac{1}{2 w_0^2} + \frac{c}{3 w_0^3}\right) = \Delta L_{\max}.$$
By Condition 4, $|L_{23}(t)| \ge L_{\min} > 0$ on $[T, t_*)$. Writing $E_{23}(t) = \frac{1}{2}\mu_{23}\dot{|r|}^2 + \frac{L_{23}^2}{2\mu_{23}|r|^2} - \frac{20}{|r|} < 0$ yields
$$|r(t)| > \frac{L_{\min}^2}{40 \mu_{23}} = \frac{9 L_{\min}^2}{800} > 0.$$
Thus all three pairwise distances remain strictly bounded away from zero, $|r(t)| \le r_{\max} < r_*$, and $|R(t)| > R_0$ on $(T, t_*)$; by energy conservation velocities remain bounded, so the solution cannot blow up or reach the boundary of the bootstrap region at any finite $t_*$. Hence $t_* = \infty$. $\blacksquare$

---

## 5. Certified Numerical Results (Reference Run — 18-Decimal Directed-Rounded Bounds)

Because adaptive step-size scheduling (`**`) and candidate basis selection (BLAS `QR`/`inv`) are non-rigorous heuristics whose rounded outputs vary slightly by CPU/libm/BLAS implementation, different platforms follow slightly different—equally rigorous—validated step sequences while certifying the same theorem `{"interval": ["1", "1"]}`. The table below records a reference run on Apple Silicon (Python 3.12, NumPy, mpmath; single core, no network), which completes in **369.28 s** real time (**33.85 MB** peak memory footprint, **46.40 MB** max RSS), taking **15,700 steps** with **393 QR re-orthogonalizations** and **0 retries**. *(Independent cross-platform replay on Linux with Python 3.13, NumPy 2.5.3, and mpmath 1.4.1 reproduced `{"interval": ["1", "1"]}` in 8.6 min with $T_{\mathrm{exact}} \in [61.462609471131757342, 61.462609471131757343]$ and terminal box radius $5.61 \times 10^{-12}$, and an independent plain-Cartesian `gmpy2` integrator sharing zero code landed within $9 \times 10^{-31}$ of the certified centre inside the parallelotope.)*

| Quantity | Direction | Certified 18-Decimal Bound |
| :--- | :---: | :--- |
| $T_{\mathrm{exact}}$ (exact dyadic, denom. $2^{76}$) | $\in$ | $[61.462609471131757341,\; 61.462609471131757342]$ |
| Max terminal box radius at $T_{\mathrm{exact}}$ | $\le$ | $0.000000000005468775$ |
| $\min_{t \in [0, T_{\mathrm{exact}}]} r_{23}(t)$ | $\ge$ | $0.000410087766671995$ |
| $\min_{t \in [0, T_{\mathrm{exact}}]} r_{12}(t)$ | $\ge$ | $0.469076009702973306$ |
| $\min_{t \in [0, T_{\mathrm{exact}}]} r_{13}(t)$ | $\ge$ | $0.070742842758813956$ |
| $\|r(T_{\mathrm{exact}})\|$ (vs. $r_* = 8/5 = 1.6$) | $\le$ | $0.290150377746543121$ |
| $R_0 \le \|R(T_{\mathrm{exact}})\|$ | $\ge$ | $7.312404939372278801$ |
| $v_0 \le \dot{\|R\|}(T_{\mathrm{exact}})$ | $\ge$ | $2.823294528225696637$ |
| $w_0 = R_0 - 8/9$ | $\ge$ | $6.423516050483389912$ |
| $v_\infty$ (lower bound on escape speed) | $\ge$ | $2.057843649357949336$ |
| $E_{23}^{\max}$ ($t \ge T_{\mathrm{exact}}$) | $\le$ | $-13.377421766125259017$ |
| $r_{\max} = 20 / (-E_{23}^{\max})$ (vs. $r_* = 1.6$) | $\le$ | $1.495056397985794859$ |
| $\|L_{23}(T_{\mathrm{exact}})\|$ | $\ge$ | $0.748225212979974126$ |
| $\Delta L_{\max}$ (total torque integral on $[T_{\mathrm{exact}}, \infty)$) | $\le$ | $0.329310406401844819$ |
| $L_{\min} = \|L_{23}(T_{\mathrm{exact}})\|_{\min} - \Delta L_{\max}$ | $\ge$ | $0.418914806578129307$ |
| $r_{\min} = 9 L_{\min}^2 / 800$ ($t \ge T_{\mathrm{exact}}$) | $\ge$ | $0.001974258170666904$ |

Both exact conservation invariants $-\frac{769}{60} \in E(X(T_{\mathrm{exact}}))$ and $0 \in L_{\mathrm{tot}}(X(T_{\mathrm{exact}}))$ pass in exact `Fraction` arithmetic. All four bootstrap inequalities hold with wide margins and can be verified directly from the directed-rounded entries above.

---

## References

- C. Burrau, *Numerische Berechnung eines Spezialfalles des Dreikörperproblems*, Astronomische Nachrichten **195** (1913), 113–118.
- V. Szebehely and C. F. Peters, *Complete solution of a general problem of three bodies*, Astronomical Journal **72** (1967), 876–883.
- E. M. Standish, Jr., *Sufficient conditions for escape in the three-body problem*, Celestial Mechanics **4** (1971), 44–48, DOI: `10.1007/BF01230319`.
- J. Yoshida, *Improved criteria for hyperbolic-elliptic motion in the general three-body problem*, Publications of the Astronomical Society of Japan **24** (1972), 391–408.
- G. F. Corliss and R. Rihm, *Validating an a priori enclosure using high-order Taylor series*, in *Scientific Computing and Validated Numerics* (G. Alefeld, A. Frommer, and B. Lang, eds.), Mathematical Research **90**, Akademie Verlag, Berlin (1996), 228–238.
- N. S. Nedialkov, K. R. Jackson, and G. F. Corliss, *Validated solutions of initial value problems for ordinary differential equations*, Applied Mathematics and Computation **105**(1) (1999), 21–68, DOI: `10.1016/S0096-3003(98)10083-8`.
- J. S. Griffith and R. D. North, *Escape or retention in the three-body problem*, Celestial Mechanics **8** (1974), 473–479 (submitted 1973).
- T. Boekholt and S. Portegies Zwart, *On the reliability of N-body simulations*, Computational Astrophysics and Cosmology **2** (2015), 2.
- T. Kapela, M. Mrozek, D. Wilczak, and P. Zgliczyński, *CAPD::DynSys: a flexible C++ toolbox for rigorous numerical analysis of dynamical systems*, Communications in Nonlinear Science and Numerical Simulation **101** (2021), 105578, DOI: `10.1016/j.cnsns.2020.105578`.

*AI-assistance disclosure: Developed and verified with AI coding assistance; all numerical enclosures, rational-constant bounds, conservation invariants, and bootstrap inequalities are verified by `run.py`.*
