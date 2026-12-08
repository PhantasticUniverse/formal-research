# Certified Two-Sided Enclosure $29/50 \le Z_c \le 45551413/50000000$ ($0.58 \le Z_c \le 0.91102826$) for the Two-Electron Atom Critical Nuclear Charge

**Certified Enclosure:**
$$\frac{29}{50} \le Z_c \le \frac{45551413}{50000000} \qquad \bigl(0.58 \le Z_c \le 0.91102826\bigr).$$

The upper bound sits $3.6 \times 10^{-8}$ above the high-precision numerical value $Z_c \approx 0.911028224077\ldots$ (Estienne, Busuttil, Moini & Drake, *Phys. Rev. Lett.* **112**, 173001 (2014); Erratum *Phys. Rev. Lett.* **113**, 039902 (2014))—approximately $2{,}000\times$ closer (`1,998×`) to the published numerical estimate than the $0.9111$ benchmark—via an independently executable exact rational (`fractions.Fraction`) variational binding certificate (floating-point arithmetic is used only to propose candidate coefficients; the final proof is verified exclusively in exact rational arithmetic; earlier and tighter exact-arithmetic upper-bound certificates were submitted the same day in OMA `#225787` at $Z_c \le 0.91102822409$ and `#225598`). The lower bound $Z_c \ge 29/50 = 0.58$ improves on Lieb's $1/2$ (Lieb 1984) via an elementary $W = r_1 + r_2$ integration-by-parts identity with completed radial squares and an angular ground-state test function (with all algebraic margins checked in exact rational arithmetic by `run.py`; literature priority for $0.58$ has not been exhaustively surveyed).

---

## 1. Theorem Statement

Let
$$H_Z = -\frac{1}{2}\Delta_1 - \frac{1}{2}\Delta_2 - \frac{Z}{|r_1|} - \frac{Z}{|r_2|} + \frac{1}{|r_1 - r_2|}$$
be the nonrelativistic two-electron atomic Hamiltonian (infinite nuclear mass, atomic units) acting on $L^2(\mathbb{R}^6)$, with essential spectrum $[-Z^2/2, \infty)$ by the HVZ theorem, and define
$$Z_c = \inf\bigl\{Z > 0 : \inf \sigma(H_Z) < -Z^2/2\bigr\}.$$

**Theorem (Upper Bound).** *At $Z = 45551413/50000000 = 0.91102826$, there exists an explicit symmetric trial function $\psi \in H^1(\mathbb{R}^6)$ with $\|\psi\|_2^2 > 0$ such that*
$$Q_Z(\psi) := \frac{1}{2}\|\nabla_1 \psi\|_2^2 + \frac{1}{2}\|\nabla_2 \psi\|_2^2 - Z \left\langle \psi, \left(\frac{1}{|r_1|} + \frac{1}{|r_2|}\right) \psi \right\rangle + \left\langle \psi, \frac{1}{|r_1 - r_2|} \psi \right\rangle < -\frac{Z^2}{2}\|\psi\|_2^2.$$
*By the Rayleigh–Ritz variational principle, $\inf \sigma(H_Z) < -Z^2/2$, and therefore $Z_c \le 45551413/50000000$.*

**Theorem (Lower Bound, $Z_c \ge 29/50 = 0.58$).** *At $Z = 29/50$, $H_Z$ has no eigenvalue $E < -Z^2/2$, and by Coulomb scaling the scaled ground-state energy $E(Z)/Z^2$ is nonincreasing in $Z$ against the fixed threshold $-1/2$; hence $Z_c \ge 29/50$.*

*Proof.* Set $r_i = |x_i|$, $n_i = x_i / r_i$, $W = r_1 + r_2$, and $d = |x_1 - x_2|$. Suppose for contradiction that $H_Z \psi = E \psi$ with $E < -Z^2/2$ and $\psi \not\equiv 0$. By below-threshold exponential decay, testing the weak eigenfunction identity first against $\min(\sqrt{1+W}, T)\psi$ yields a uniform $H^1$ bound controlling $\int W|\nabla \psi|^2$, after which testing against $\min(W, T)\psi$ and passing to $T \to \infty$ gives $\mathrm{Re}\langle W\psi, (H_Z + Z^2/2)\psi\rangle = (E + Z^2/2)\int W|\psi|^2 < 0$. Integrating by parts using $\nabla_i W = n_i$ and $\nabla_i \cdot n_i = 2/r_i$ in $\mathbb{R}^3$ yields the exact identity
$$\left(E + \frac{Z^2}{2}\right)\int W|\psi|^2 = \frac{1}{2}\sum_{i=1}^2 \int \left[r_i\left|\nabla_i\psi + \frac{n_i}{r_i}\psi\right|^2 + r_j\left|\nabla_i\psi + Z n_i\psi\right|^2\right] + \int \left(\frac{W}{d} - 2Z\right)|\psi|^2 \qquad (j \ne i).$$
Write $x = Z\min(r_1, r_2)$, $y = Z\max(r_1, r_2)$, $s = xy/(x+y)$, and $v = xy/(x+y)^2 \in [0, 1/4]$. Completing the radial squares via $A|u + a|^2 + B|u + b|^2 \ge \frac{AB}{A+B}|a - b|^2$ retains the pointwise radial penalty
$$P = \frac{Z}{2}\frac{xy}{x+y}\left[\left(1 - \frac{1}{x}\right)^2 + \left(1 - \frac{1}{y}\right)^2\right] = Z\left(s - 1 + \frac{1 - 2v}{2s}\right) \ge Z\left(\sqrt{2 - 4v} - 1\right).$$
For the angular part at fixed radii $(r_1, r_2)$, set $\kappa_i = W/(2r_i^2)$, $k = \kappa_1 + \kappa_2$, and $t = n_1 \cdot n_2 \in [-1, 1]$. Since $d = W\sqrt{1 - 2v(1+t)}$, convexity of $(1-u)^{-1/2}$ gives $W/d - 1 \ge v(1+t)$. Applying $-\sum_i \kappa_i \Delta_{S^2,i} + v(1+t)$ to the strictly positive test function $g = \exp(-vt/(2k))$ on $S^2 \times S^2$ and dividing by $g$ (using $\Delta_i t = -2t$ and $|\nabla_i t|^2 = 1 - t^2$) yields $v - \frac{v^2}{4k}(1-t^2) \ge v - \frac{v^2}{4k}$, so the angular kinetic energy plus $W/d - 1$ is bounded below by $v - v^2/(4k)$. We now verify $P + (\text{angular} + W/d - 1) > 2Z - 1 = 4/25$ in two exhaustive cases:
1. **$\max(r_i) \le 23/2$:** Since $m \mapsto \frac{m+M}{2}(m^{-2} + M^{-2})$ is strictly decreasing on $(0, M]$, $k \ge 2/\max(r_i) \ge 4/23$. At $Z = 29/50$, $Z^2(2 - 4v) - (Z + (1-4v)/5)^2 = \frac{161 - 244v - 1600v^2}{2500}$ is concave and nonnegative at $v = 0$ and $v = 1/4$, so $P \ge (1-4v)/5$. Adding $v - 23v^2/16$ gives $\frac{1}{5} + \frac{v}{5} - \frac{23}{16}v^2 \ge \frac{41}{256} > \frac{4}{25}$ on $[0, 1/4]$ (margin $1/6400$).
2. **$\max(r_i) > 23/2$:** Here $y > a := \frac{29}{50}\cdot\frac{23}{2} = \frac{667}{100} > 1$. Dropping the nonnegative angular and $W/d - 1$ terms, $(1-1/y)^2 \ge B := (1-1/a)^2$ and $xy/(x+y) \ge x/(1 + x/a)$ give $P/Z \ge \frac{(1+B)x - 2 + 1/x}{2(1 + x/a)}$. With $q = 8/29$ ($Zq = 4/25$), AM–GM yields $P/Z \ge q$ since $(1 + B - 2q/a) - (1+q)^2 = \frac{5377}{444889} > 0$.

Thus the right-hand side is strictly positive, contradicting $(E + Z^2/2)\int W|\psi|^2 < 0$. $\square$

---

## 2. Variational Basis and Exact Rational Integration

We construct a 5-shell symmetric Hylleraas basis of $N = 299$ functions:
$$\phi_k(r_1, r_2, r_{12}) = \bigl(r_1^{a_k} r_2^{b_k} e^{-\alpha_k r_1 - \beta_k r_2} + r_2^{a_k} r_1^{b_k} e^{-\alpha_k r_2 - \beta_k r_1}\bigr) r_{12}^{c_k},$$
with non-negative integers $a_k, b_k, c_k \in \mathbb{Z}_{\ge 0}$ and positive rational decay exponents $(\alpha_k, \beta_k)$ capturing both the tightly bound inner electron ($\alpha = 91/100$) and the diffuse near-threshold outer electron ($\beta \in \{91/100,\, 1/2,\, 1/5,\, 1/16,\, 1/64\}$):

| Shell | $(\alpha, \beta)$ | Degree cap $a+b+c \le d_{\max}$ | Symmetry | Functions |
|---|---|---:|---|---:|
| Compact | $(91/100,\; 91/100)$ | $6$ | $a \le b$ | 50 |
| Mid-shell | $(91/100,\; 1/2)$ | $7$ | all | 120 |
| Diffuse | $(91/100,\; 1/5)$ | $6$ | all | 84 |
| Ultra-diffuse | $(91/100,\; 1/16)$ | $4$ | all | 35 |
| Threshold tail | $(91/100,\; 1/64)$ | $2$ | all | 10 |

**Membership in $H^1(\mathbb{R}^6)$.** Each primitive term $r_1^a r_2^b r_{12}^c e^{-\alpha r_1 - \beta r_2}$ with $a,b,c \ge 0$ and $\alpha, \beta > 0$ is continuous on $\mathbb{R}^6$, smooth away from the codimension-$3$ singular set $\{r_1 = 0\} \cup \{r_2 = 0\} \cup \{r_{12} = 0\}$, exponentially decaying at infinity, and has weak gradient in $L^2(\mathbb{R}^6)$ (since $|\nabla_1 r_1| = |\nabla_2 r_2| = 1$ and $|\nabla_1 r_{12}| = |\nabla_2 r_{12}| = 1$ a.e.). Thus $\psi = \sum_{k=1}^N c_k \phi_k \in H^1(\mathbb{R}^6)$, the exact quadratic-form domain of $H_Z$, with no boundary or distributional cusp corrections needed.

**Closed-form exact rational bipolar integrals.** In $(r_1, r_2, r_{12})$ coordinates, the volume element for rotationally invariant integrands is $d^3 r_1\, d^3 r_2 = 8\pi^2 r_1 r_2 r_{12}\, dr_1\, dr_2\, dr_{12}$ over $r_1, r_2 \ge 0$ and $|r_1 - r_2| \le r_{12} \le r_1 + r_2$. For all integers $a, b, c \ge -1$ and rationals $p, q > 0$, define
$$I(a, b, c; p, q) := \frac{1}{8\pi^2} \iint_{\mathbb{R}^6} r_1^a r_2^b r_{12}^c e^{-p r_1 - q r_2}\, d^3 r_1\, d^3 r_2.$$
Integrating $r_{12}$ first gives $\int_{|r_1-r_2|}^{r_1+r_2} r_{12}^{c+1}\, dr_{12} = \bigl((r_1+r_2)^{c+2} - |r_1-r_2|^{c+2}\bigr)/(c+2)$. Splitting into $r_1 \ge r_2$ (substituting $r_1 = r_2 + x$, $x \ge 0$) and $r_2 \ge r_1$ (swapping $(a, p) \leftrightarrow (b, q)$) yields the exact finite rational sum
$$I(a,b,c;p,q) = \frac{H(a+1, b+1, c+2; p, q) + H(b+1, a+1, c+2; q, p)}{c + 2},$$
where
$$H(A,B,C;p,q) = \sum_{k=0}^{A} \sum_{j=1}^{C} \binom{A}{k} \binom{C}{j} 2^j \frac{(A+C-k-j)!\,(B+k+j)!}{p^{A+C-k-j+1}\,(p+q)^{B+k+j+1}}.$$

**Exact kinetic quadratic form.** For radial functions $u(r_1, r_2, r_{12})$ and $v(r_1, r_2, r_{12})$,
$$\nabla_1 u \cdot \nabla_1 v = u_1 v_1 + u_{12} v_{12} + \frac{r_1^2 + r_{12}^2 - r_2^2}{2 r_1 r_{12}} (u_1 v_{12} + u_{12} v_1),$$
with the symmetric expression for $\nabla_2 u \cdot \nabla_2 v$. Every term reduces to a finite rational combination of $I(a, b, c; p, q)$ with $a, b, c \ge -1$.

**Exact rational verification.** In `run.py`, the exact rational matrices $S, T, V_{\mathrm{en}}, V_{\mathrm{ee}}$ are constructed entirely in `fractions.Fraction`. An untrusted 40-digit shifted inverse iteration (`mpmath.lu_solve`) proposes a candidate vector $c$, which is quantized to exact rationals (`10^-24` grid). The final proof evaluates $\|\psi\|_2^2 / (8\pi^2) = c^T S c$ and $(Q_Z(\psi) + \frac{Z^2}{2}\|\psi\|_2^2)/(8\pi^2) = c^T(T - Z V_{\mathrm{en}} + V_{\mathrm{ee}} + \frac{Z^2}{2} S)c$ exclusively in exact `fractions.Fraction` arithmetic, verifying $c^T S c > 0$ and excess $< 0$ (yielding $E - (-Z^2/2) \approx -1.18 \times 10^{-9} < 0$).

---

## 3. Reproducibility

```bash
python3 -I run.py
```
- **Dependencies:** Python 3, `numpy`, `mpmath`.
- **Runtime:** $\approx 50\text{–}60\ \mathrm{s}$ on a single core; peak RSS $\approx 170\ \mathrm{MiB}$.
- **Output:** Final stdout line is `{"interval": ["29/50", "45551413/50000000"]}`.
- **Fail-closed checks:** Every invariant raises `RuntimeError` if violated (including independent exact checks on the $1s^2$ orbital and the $r_{12}$-correlated gradient formula).

---

## 4. References

1. H. Bethe, *Berechnung der Elektronenaffinität des Wasserstoffs*, Zeitschrift für Physik **57** (1929), 815–821.
2. E. A. Hylleraas, *Neue Berechnung der Energie des Heliums im Grundzustande, sowie des tiefsten Terms von Ortho-Helium*, Zeitschrift für Physik **54** (1929), 347–366.
3. R. N. Hill, *Proof that the $\mathrm{H}^-$ ion has only one bound state*, Physical Review Letters **38** (1977), 643–646.
4. E. H. Lieb, *Bound on the maximum negative ionization of atoms and molecules*, Physical Review A **29** (1984), 3018–3028.
5. J. D. Baker, D. E. Freund, R. N. Hill, and J. D. Morgan III, *Radius of convergence and analytic behavior of the $1/Z$ expansion*, Physical Review A **41** (1990), 1247–1273, DOI `10.1103/PhysRevA.41.1247`.
6. A. V. Sergeev and S. Kais, *Critical nuclear charges for $N$-electron atoms*, International Journal of Quantum Chemistry **75** (1999), 533–542.
7. C. S. Estienne, M. Busuttil, A. Moini, and G. W. F. Drake, *Critical nuclear charge for two-electron atoms*, Physical Review Letters **112** (2014), 173001; Erratum: Physical Review Letters **113** (2014), 039902.
8. A. W. King, L. C. Rhodes, C. A. Readman, and H. Cox, *Effect of nuclear motion on the critical nuclear charge for two-electron atoms*, Physical Review A **91** (2015), 042512.

---

*AI-assistance disclosure: This verification script, basis design, and documentation were developed with AI assistance; all integrals and the final variational binding inequality are verified strictly in exact rational arithmetic (`fractions.Fraction`) by `run.py`.*
