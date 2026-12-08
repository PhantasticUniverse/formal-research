# Certified Upper Bound $Z_c \le 45551413/50000000 = 0.91102826$ for the Two-Electron Atom Critical Nuclear Charge

**Certified Enclosure:**
$$\frac{1}{2} \le Z_c \le \frac{45551413}{50000000} \qquad \bigl(0.5 \le Z_c \le 0.91102826\bigr).$$

This upper bound sits $3.6 \times 10^{-8}$ above the high-precision numerical value $Z_c \approx 0.911028224077\ldots$ (Estienne, Busuttil, Moini & Drake, *Phys. Rev. Lett.* **112**, 173001 (2014); Erratum *Phys. Rev. Lett.* **113**, 039902 (2014))—approximately $2{,}000\times$ closer (`1,998×`) to the published numerical estimate than the $0.9111$ benchmark. Its contribution is an independently executable exact rational (`fractions.Fraction`) variational binding certificate (floating-point arithmetic is used only to propose candidate coefficients; the final proof is verified exclusively in exact rational arithmetic), rather than a new numerical estimate. The lower endpoint $1/2$ is Lieb's rigorous bound $N < 2Z + 1$ (Lieb 1984).

---

## 1. Theorem Statement

Let
$$H_Z = -\frac{1}{2}\Delta_1 - \frac{1}{2}\Delta_2 - \frac{Z}{|r_1|} - \frac{Z}{|r_2|} + \frac{1}{|r_1 - r_2|}$$
be the nonrelativistic two-electron atomic Hamiltonian (infinite nuclear mass, atomic units) acting on $L^2(\mathbb{R}^6)$, with essential spectrum $[-Z^2/2, \infty)$ by the HVZ theorem, and define
$$Z_c = \inf\bigl\{Z > 0 : \inf \sigma(H_Z) < -Z^2/2\bigr\}.$$

**Theorem.** *At $Z = 45551413/50000000 = 0.91102826$, there exists an explicit symmetric trial function $\psi \in H^1(\mathbb{R}^6)$ with $\|\psi\|_2^2 > 0$ such that*
$$Q_Z(\psi) := \frac{1}{2}\|\nabla_1 \psi\|_2^2 + \frac{1}{2}\|\nabla_2 \psi\|_2^2 - Z \left\langle \psi, \left(\frac{1}{|r_1|} + \frac{1}{|r_2|}\right) \psi \right\rangle + \left\langle \psi, \frac{1}{|r_1 - r_2|} \psi \right\rangle < -\frac{Z^2}{2}\|\psi\|_2^2.$$
*By the Rayleigh–Ritz variational principle, $\inf \sigma(H_Z) < -Z^2/2$, and therefore $Z_c \le 45551413/50000000$.*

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
python3 -O -I run.py
```
- **Dependencies:** Python 3, `numpy`, `mpmath`.
- **Runtime:** $\approx 50\text{–}60\ \mathrm{s}$ on a single core; peak RSS $\approx 170\ \mathrm{MiB}$.
- **Output:** Final stdout line is `{"interval": ["1/2", "45551413/50000000"]}`.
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
