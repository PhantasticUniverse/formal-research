# Certified Enclosure of the Limiting Steepness of the Extreme Deep-Water Stokes Wave

## Certified Result

We prove rigorously that the limiting steepness $s_{\mathrm{ext}} = H / \lambda$ (crest-to-trough height over wavelength) of the unique extreme periodic irrotational deep-water Stokes wave with a $120^\circ$ crest corner satisfies

$$s_{\mathrm{ext}} \in [0.14106348055,\; 0.14106348742], \qquad \text{width} = 6.870 \times 10^{-9} < 10^{-8}.$$

This encloses the numerical benchmark value $0.14106348398\ldots$ to width $6.870 \times 10^{-9}$, meeting the target tolerance of $10^{-8}$, where $s_{\mathrm{ext}} = H / \lambda$ is the height-to-wavelength ratio of the extreme $120^\circ$-corner Stokes wave itself.

---

## 1. Functional Setting, Continuous Extension, and Uniqueness

In Nekrasov's conformal-mapping formulation of $2\pi$-periodic, symmetric, irrotational gravity waves on infinitely deep water (Amick, Fraenkel & Toland 1982; Kuznetsov 2020), the surface inclination angle $\theta : [0, \pi] \to \mathbb{R}$ (with $s = 0$ at the crest and $s = \pi$ at the trough, extended as an odd $2\pi$-periodic function) of the extreme wave solves the limiting singular integral equation

$$\theta(s) = \mathcal{N}[\theta](s) := \frac{1}{3\pi} \int_0^\pi K(s, t)\,\frac{\sin\theta(t)}{f(t)}\,dt, \qquad f(t) := \int_0^t \sin\theta(u)\,du,$$

with logarithmic kernel

$$K(s, t) := \log\left|\frac{\sin\frac{s+t}{2}}{\sin\frac{s-t}{2}}\right| > 0 \quad \text{for } (s, t) \in (0, \pi)^2,\; s \neq t,$$

and boundary values $\theta(0^+) = \pi/6$ (the $120^\circ$ crest corner) and $\theta(\pi) = 0$.

From the conformal map $\frac{dx}{ds} + i\frac{dy}{ds} = \frac{\lambda}{2\pi} e^{\tau(s) - i\theta(s)}$ and Bernoulli's law at the free surface with crest stagnation $q(0) = 0$, one has $e^{-3\tau(s)} = C f(s)$ for a positive constant $C$. Integrating $\frac{dx}{ds}$ and $-\frac{dy}{ds}$ over $[0, \pi]$ cancels $C^{-1/3}$ and yields the exact steepness functional

$$s_{\mathrm{ext}} = \frac{H}{\lambda} = \frac{\frac{3}{4} \, I_{\sin}(\theta)^{2/3}}{I_{\cos}(\theta)}, \qquad I_{\sin}(\theta) := \int_0^\pi \sin\theta(u)\,du, \qquad I_{\cos}(\theta) := \int_0^\pi \cos\theta(s) \, f(s)^{-1/3}\,ds.$$

**Closed Affine Metric Space.** We work in the closed affine subset

$$X := \bigl\{\theta \in C([0, \pi]) : \theta(0) = \pi/6,\; \theta(\pi) = 0\bigr\} \subset C([0, \pi])$$

equipped with the complete uniform metric $d(\theta_1, \theta_2) = \|\theta_1 - \theta_2\|_\infty$. For any $\theta \in \overline{B}(\tilde\theta, r) \subset X$ with $f(t) > 0$ on $(0, \pi]$ (guaranteed since $\tilde f(t)/t \ge c_f > 0.20$ and $r < 10^{-8}$), continuity of $\theta$ at $0$ gives $\lim_{t \downarrow 0} \frac{t\sin\theta(t)}{f(t)} = 1$, hence

$$\lim_{s \downarrow 0} \mathcal{N}[\theta](s) = \frac{1}{3\pi} \int_0^\infty \log\left|\frac{1+\xi}{1-\xi}\right|\frac{d\xi}{\xi} = \frac{1}{3\pi}\cdot\frac{\pi^2}{2} = \frac{\pi}{6},$$

and $K(\pi, t) = 0$ gives $\mathcal{N}[\theta](\pi) = 0$. Defining $\mathcal{N}[\theta](0) := \lim_{s \downarrow 0} \mathcal{N}[\theta](s) = \pi/6$ extends $\mathcal{N}[\theta]$ continuously to $[0, \pi]$, so $\mathcal{N}$ maps $\overline{B}(\tilde\theta, r) \subset X$ into $X$.

**Global Uniqueness & Prior Rigorous Enclosure.** By Kobayashi (2010), the limiting Nekrasov integral equation admits a unique odd solution $\theta^*$ with $\theta^*(s) > 0$ on $(0, \pi)$ (complementing the constructive existence proof of Fraenkel 2007 and local uniqueness of Fraenkel & Harwin 2010). Kobayashi (2010) also obtained a rigorous computer-assisted enclosure of $\theta^*$ in $C([0, \pi])$ (at the $\sim 10^{-3}$–$10^{-2}$ level, which implies a correspondingly coarse enclosure of $H/\lambda$); our contraction certificate narrows the uniform enclosure radius to $r = 5.6242 \times 10^{-9}$, yielding $H/\lambda \in [0.14106348055, 0.14106348742]$ (width $6.870 \times 10^{-9} < 10^{-8}$). By Amick, Fraenkel & Toland (1982), any extreme deep-water Stokes wave solves this equation with $\theta(0^+) = \pi/6$.

---

## 2. Exact Preimage Eigenbasis, Positivity of $\tilde\theta$, and Residual Bound

Let $\mathcal{K}[g](s) := \frac{1}{3\pi} \int_0^\pi K(s, t)\,g(t)\,dt$. For any $\alpha > 0$, $F_\alpha(z) = (1 - z)^\alpha - 1$ is holomorphic on $|z| < 1$ with real Taylor coefficients, $F_\alpha(0) = 0$, and boundary values $F_\alpha(e^{is}) = U_\alpha(s) + i\psi_\alpha(s)$ on $s \in (0, \pi)$, where

$$\psi_\alpha(s) = -\left(2\sin\frac{s}{2}\right)^\alpha \sin\!\left(\alpha\frac{\pi - s}{2}\right), \qquad \phi_\alpha(t) := -3 U_\alpha'(t) = -3\alpha\left(2\sin\frac{t}{2}\right)^{\alpha - 1} \cos\!\left(\frac{\alpha\pi - (\alpha+1)t}{2}\right).$$

By the periodic Hilbert-transform relation $\frac{d}{ds}\mathcal{K}[g](s) = \frac{1}{3}\mathcal{H}[g](s)$ and $\psi_\alpha(0) = \psi_\alpha(\pi) = 0$, we obtain the exact closed-form identity $\mathcal{K}[\phi_\alpha](s) = \psi_\alpha(s)$ for all $s \in [0, \pi]$ and $\alpha > 0$, together with $\mathcal{K}\!\left[\frac{1}{2}\cot\frac{t}{2}\right](s) = \frac{\pi - s}{6}$ and $\mathcal{K}[3k\sin(kt)](s) = \sin(ks)$ for all integers $k \ge 1$.

Let $\alpha_1 \approx 0.80267907$, $\alpha_2 \approx 2.90659090$, and $\alpha_3 \approx 4.93829866$ be the first three positive roots of $\tan(\pi\alpha/2) = \sqrt{3}(\alpha + 1)$, each rigorously enclosed to width $< 10^{-24}$ via Intermediate Value Theorem bisection in 30-digit `mpmath.iv`. We define

$$\tilde\theta(s) = \frac{\pi - s}{6} + \sum_{j=1}^{16} c_j \psi_{\beta_j}(s) + \sum_{k=1}^{20} a_k \sin(k s),$$

with exponents $\beta_j \in \{m\alpha_1\}_{m=1}^6 \cup \{m\alpha_1+1\}_{m=1}^4 \cup \{\alpha_1+2, 2\alpha_1+2, \alpha_2, \alpha_2+\alpha_1, \alpha_2+1, \alpha_3\}$ and exact rational coefficients $c_j, a_k \in \mathbb{Q}$ satisfying exact cancellation of the ordinary linear term $-\frac{1}{6} + \sum_{k=1}^{20} k a_k = 0$ (verified in exact `fractions.Fraction` arithmetic).

**Certified Positivity of $\tilde\theta$ on $(0, \pi)$.** Before invoking monotonicity of $\tilde f(t) = \int_0^t \sin\tilde\theta(u)\,du$, `run.py` certifies $0 < \tilde\theta(s) < 0.54 < \pi/2$ on all of $(0, \pi)$:
- on $[0, 0.001]$ via an analytic power bound ($\tilde\theta \ge 0.52209$),
- on $[0.001, 2.99]$ via 200 interval Taylor panels ($\tilde\theta \ge 0.02050$),
- on $[2.99, \pi]$ (covering exact `mp.iv.pi`) via 40 interval derivative panels ($\tilde\theta'(s) \le -0.1192 < 0$), which combined with $\tilde\theta(\pi) = 0$ identically proves $\tilde\theta(s) > 0$ on $[2.99, \pi)$.

**Residual Bound.** By the exact preimage identity,

$$\mathcal{N}[\tilde\theta](s) - \tilde\theta(s) = \frac{1}{3\pi} \int_0^\pi K(s, t)\,g(t)\,dt, \qquad g(t) := \frac{\sin\tilde\theta(t)}{\tilde f(t)} - \frac{1}{2}\cot\frac{t}{2} - \sum_{j=1}^{16} c_j \phi_{\beta_j}(t) - \sum_{k=1}^{20} 3k a_k \sin(kt).$$

Because $K(s, t) > 0$ and $K(s, t) \le \log\left|\frac{s+t}{s-t}\right|$ for all $s, t \in (0, \pi)$ (since $x \mapsto \tan(x)/x$ is strictly increasing on $(0, \pi/2)$):

1. **Crest interval $[0, t_0]$ ($t_0 = 10^{-6}$):** The leading $t^{\alpha_1 - 1}$ terms in $\frac{\sin\tilde\theta(t)}{\tilde f(t)} - \frac{1}{t}$ and $c_1\phi_{\alpha_1}(t)$ cancel identically by $\tan(\pi\alpha_1/2) = \sqrt{3}(\alpha_1 + 1)$, and the $O(1)$ term vanishes by $-\frac{1}{6} + \sum k a_k = 0$. For the fractional-power remainder of $\psi_{\alpha_1}(t)$, write $q(t) := \frac{2\sin(t/2)}{t} \in [1 - t^2/24, 1]$; since $\alpha_1 \in (0, 1)$, $0 \le 1 - q(t)^{\alpha_1} \le 1 - q(t) \le t^2/24$, while $\sup_{0 \le t \le t_0} |\cos(\alpha_1(\pi - t)/2)| < 0.32$ gives $|\sin(\alpha_1(\pi - t)/2) - \sin(\pi\alpha_1/2)| \le 0.32\,\frac{\alpha_1}{2}\,t$, and combining both errors yields $0.32\,\frac{\alpha_1}{2}\,t + \frac{t^2}{24} \le \frac{\alpha_1}{2}\,t + \frac{\alpha_1}{24}\,t^2$ throughout $[0, t_0]$ for the certified $\alpha_1$. Combining these bounds in `mpmath.iv` gives $|g(t)| \le C_{g,2}\,t^{2\alpha_1 - 1}$ on $(0, t_0]$, contributing $Y_0 \le 1.221 \times 10^{-11}$.
2. **Graded region $[10^{-6}, 0.3]$ (500 geometric panels) and smooth region $[0.3, \pi]$ (220 uniform panels, right endpoint exact `mp.iv.pi`):** On each panel $[a, b]$ we propagate $\tilde f$ and bound $\sup_{t \in [a, b]} |g(t)|$ via order-6 Taylor jets with outward-rounded Lagrange remainder in `mpmath.iv`. Using $\sup_s \frac{1}{3\pi}\int_a^b K(s, t)\,dt \le \frac{b-a}{3\pi}(\log\frac{4b}{b-a} + 1)$ on the geometric panels and $\sup_s \frac{1}{3\pi}\int_0^\pi K(s, t)\,dt = \frac{4G}{3\pi} < \frac{4 \cdot (916/1000)}{3\pi}$ (where $G < 916/1000$ is certified in `run.py` by an exact alternating `Fraction` sum to $n = 100$) on $[0.3, \pi]$, we certify

$$\|\mathcal{N}[\tilde\theta] - \tilde\theta\|_\infty \le Y = Y_0 + Y_{\mathrm{geo}} + Y_{\mathrm{unif}} \le 2.7589 \times 10^{-10}.$$

---

## 3. Global $L^\infty$ Contraction, Positivity-Preserving Banach Iteration, and Uniqueness

For any $\theta \in \overline{B}(\tilde\theta, r) \subset X$, the Fréchet derivative $D\mathcal{N}[\theta] : C([0, \pi]) \to C([0, \pi])$ has the Fubini representation

$$D\mathcal{N}[\theta](\eta)(s) = \frac{1}{3\pi} \int_0^\pi \cos\theta(u)\,M_\theta(s, u)\,\eta(u)\,du, \qquad M_\theta(s, u) := \frac{K(s, u)}{f(u)} - \int_u^\pi K(s, t)\frac{\sin\theta(t)}{f(t)^2}\,dt.$$

We bound $\|D\mathcal{N}[\tilde\theta]\|_{L^\infty \to L^\infty}$ in two regimes:

- **Small $s \in (0, s_*]$ ($s_* = 0.005$, cutoff $U_{\mathrm{cut}} \approx 0.0505$):** Compare $M_{\tilde\theta}(s, u)$ to the exact half-line scaling kernel $M_0(s, u) = -\frac{2}{s}\log|1 - s^2/u^2|$ (whose $L^1$ norm against $\frac{\cos(\pi/6)}{3\pi}$ is exactly $\frac{4\log(1 + \sqrt{2})}{\sqrt{3}\pi} \approx 0.64790$). For the kernel difference $K_\infty(s, t) - K(s, t) = q(|s-t|/2) - q((s+t)/2)$ with $q(x) := \log(\sin x / x)$, `run.py` enforces the cutoff $(s_* + U_{\mathrm{cut}})/2 \le 0.03$. On $|x| \le 0.03$, $q'(0) = 0$ and $|q''(x)| = |1/x^2 - 1/\sin^2 x| < 0.34$, so $|q'(x)| \le 0.34\,x$, giving $0 \le K_\infty(s, t) - K(s, t) \le 0.17\bigl((s+t)^2/4 - (s-t)^2/4\bigr) = 0.17\,s t$; integrating $\frac{2}{u}(0.17 s u) + u \cdot \frac{2}{u^2}(0.17 s u)$ over $(0, U_{\mathrm{cut}}]$ yields the factor $4 \cdot 0.17 = 0.68$. Combined with profile deviation, truncation, and tail $[U_{\mathrm{cut}}, \pi]$ in `mpmath.iv`, this gives $L_{3\mathrm{A}} \le 0.86353$.
- **Remaining $s \in [s_*, \pi]$:** Partitioning $[0, \pi]$ into $486$ panels with exact right endpoint `mp.iv.pi` (using $K(s, \pi) = 0$ identically and exact monotonicity of $K(s, t)$ on separated rectangles, closed-form logarithmic bounds on diagonal/adjacent panels, and integration by parts on $[0, u_1]$ with $u_1 = 5\times 10^{-5}$) yields $L_{3\mathrm{B}} \le 0.94850$.

Thus $\|D\mathcal{N}[\tilde\theta]\|_{L^\infty \to L^\infty} \le L_0 \le 0.94850 < 1$. Adding the explicit Fubini Lipschitz perturbation bound $C_{\mathrm{lip}} r$ (using certified $c_f \ge 0.20272$), `run.py` verifies $L_{\mathrm{ball}} = L_0 + C_{\mathrm{lip}} r \le 0.94850 < 1$ and $Y + L_{\mathrm{ball}} r \le r$ at $r = 5.6242 \times 10^{-9}$.

**Positivity-Preserving Banach Iteration.** By the Banach Contraction Mapping Theorem on $\overline{B}(\tilde\theta, r) \subset X$, the Picard sequence $\theta_0 := \tilde\theta$, $\theta_{n+1} := \mathcal{N}[\theta_n]$ stays in $\overline{B}(\tilde\theta, r)$ and converges uniformly to the unique fixed point $\theta^* \in \overline{B}(\tilde\theta, r)$. Since $\theta_0 = \tilde\theta \ge 0$ and every $\theta \in \overline{B}(\tilde\theta, r)$ satisfies $\theta(s) \le 0.54 + r < \pi/2$, induction shows that if $\theta_n \ge 0$ on $[0, \pi]$ then $\sin\theta_n \ge 0$ on $[0, \pi]$ (and strictly positive near $0$), hence $\theta_{n+1} = \mathcal{N}[\theta_n] \ge 0$ because $K(s, t) > 0$ on $(0, \pi)^2$. Passing to the uniform limit gives $\theta^*(s) \ge 0$ on $[0, \pi]$; since $\theta^*(0) = \pi/6 > 0$ and $K(s, t) > 0$ on $(0, \pi)^2$, the integral equation $\theta^* = \mathcal{N}[\theta^*]$ immediately implies $0 < \theta^*(s) < \pi/2$ strictly for every $s \in (0, \pi)$. By Kobayashi (2010), $\theta^*$ is the unique extreme deep-water Stokes wave.

---

## 4. Steepness Propagation and Reproduction

The order-6 Taylor jet loop simultaneously encloses $I_{\sin}(\tilde\theta)$ to width $9.74 \times 10^{-15}$ and $I_{\cos}(\tilde\theta)$ to width $9.60 \times 10^{-10}$, and rigorously propagates $\|\theta^* - \tilde\theta\|_\infty \le r$ into $I_{\sin}(\theta^*)$ and $I_{\cos}(\theta^*)$. Final decimal rounding is verified in exact `fractions.Fraction` arithmetic via exact binary-to-`Fraction` conversion of the `mpmath.iv` endpoints, yielding

$$s_{\mathrm{ext}} \in [0.14106348055,\; 0.14106348742].$$

To reproduce:

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -O -I run.py
```

- **Dependencies:** Python 3 standard library + `mpmath==1.3.0` (zero `numpy`, zero `scipy`, zero `assert` statements).
- **Runtime & resources:** ~55 s on 1 CPU core, ~23 MB peak RSS.

---

## References

- C. J. Amick, L. E. Fraenkel & J. F. Toland (1982), *On the Stokes conjecture for the wave of extreme form*, Acta Math. 148, 193–214.
- L. E. Fraenkel (2007), *A constructive existence proof for the extreme Stokes wave*, Arch. Ration. Mech. Anal. 183, 187–214.
- L. E. Fraenkel & P. J. Harwin (2010), *On the local uniqueness and the profile of the extreme Stokes wave*, Eur. J. Appl. Math. 21(2), 137–163.
- K. Kobayashi (2010), *On the global uniqueness of Stokes' wave of extreme form*, IMA J. Appl. Math. 75(5), 647–675.
- N. G. Kuznetsov (2020), *A tale of two Nekrasov's integral equations*, `arXiv:2009.01754`.
- B. Deconinck, S. A. Dyachenko, P. M. Lushnikov & A. Semenova (2023), *The instability of near-extreme Stokes waves*, PNAS 120(32) / `arXiv:2211.05473`.

*AI-assistance disclosure:* This proof architecture, basis construction, interval-arithmetic verifier, and documentation were developed with AI assistance and verified end-to-end by independent outward-rounded `mpmath.iv` execution and fault-injection testing.
