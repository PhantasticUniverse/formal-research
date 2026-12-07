# Certified Two-Sided Enclosure for the BB84 One-Way Error Threshold $p^*$

**Problem:** `bb84-one-way-error-threshold`  
**Certified Result:** $p^* \in \left[\frac{13303}{100000},\; \frac{1464466094067263}{10^{16}}\right] = [0.13303,\; 0.1464466094067263]$  
**Authoring & Verification Date:** 2026-12-08  

---

## 1. Summary of Result

For the asymptotic one-way secret-key error threshold $p^* = \sup\{p \in [0, 1/2] : K_{\to}(p) > 0\}$ of symmetric BB84, we provide an independently reproduced, rigorously certified finite-inner-block construction at $13.303\%$ on the lower bound while retaining the sharp phase-covariant cloning upper bound (note: D. Titov's Dec.\ 5, 2026 Physics Commons issue #231 discusses a correlated-preprocessing analytical bound of $(2-\sqrt{3})/2 \approx 0.133975$ under mathematical review, with checker score $0.13011$; our contribution is a fully certified finite-block $k = 260$ enclosure independently reproduced across all 75 active spin sectors):

$$p^* \in \left[\frac{13303}{100000},\; \frac{1464466094067263}{10^{16}}\right] \qquad (\text{width } 0.0134166094).$$

| Reference | Lower Bound | Upper Bound | Interval Width |
|---|---|---|---|
| Refereed literature (Kern–Renes 2008 + Moroder–Curty–Lütkenhaus 2006) | $0.129379$ | $0.14644661$ | $0.017068$ |
| i.i.d. noisy preprocessing + cat code (Titov 2026; prior certified bound) | $0.13115101$ | $0.14644661$ | $0.01529560$ |
| **This work ($k = 260$ ferromagnetic correlated preprocessing + exact Schur–Weyl Löwner–Heinz certification)** | **$0.13303$** | **$0.1464466094067263$** | **$0.01341661$** |

---

## 2. Method & Independent Certification Scheme

### 2.1 Lower Bound ($p^* \ge 13303/100000 = 0.13303$)

We construct a strictly one-way (Alice $\to$ Bob, zero feedback) protocol operating on blocks of $k = 260$ BB84 rounds:

1. **Correlated ferromagnetic noisy preprocessing & one-way syndrome post-selection:**
   After $Z$-basis measurement and standard Bell-diagonal symmetrization, Alice's $k$-bit raw key block $X \in \{0, 1\}^k$ is uniform. Alice independently samples correlated noise $N \in \{0, 1\}^k$ with permutation-symmetric Hamming-weight probability $P(N = n) = w_{\mathrm{wt}(n)} / Z_w$, where $w_j \in \mathbb{Z}_{>0}$ are exact positive integers discretizing $\exp\!\bigl(a_2 x_j^2 + \delta x_j e^{-c x_j^2}\bigr)$ ($x_j = (k/2 - j)/\sqrt{k}$, $a_2 = 1.85$, $c = 0.05$, $\delta = 0.08$) and $Z_w = \sum_{j=0}^k \binom{k}{j} w_j$. Alice forms $V = X \oplus N$ and sends the one-way keep indicator $\mathbf{1}_{S=0}$ for the repetition syndrome $S = (V_1 \oplus V_2, \dots, V_1 \oplus V_k) = 0$ (i.e., $V \in \{0^k, 1^k\}$). Because $X$ is uniform, $P(S = 0) = 2^{1-k} > 0$, $P(V_1 = 0 \mid S = 0) = P(V_1 = 1 \mid S = 0) = 1/2$, and
   $$P(X = x \mid V_1 = 0, S = 0) = p_N(x), \qquad P(X = x \mid V_1 = 1, S = 0) = p_N(\bar{x}).$$
   Alice then applies an outer $m$-block repetition (cat) code on the kept blocks, announcing one-way parity differences $U = (V^{(1)} \oplus V^{(2)}, \dots, V^{(1)} \oplus V^{(m)})$.

2. **Exact single-round isometry + flag-dephasing reduction to $t = p^2$:**
   For $p = 0$ the channel is trivially noiseless; for any $0 < p \le 1/2$ and any Bell-diagonal state $\rho_{AB}(p, t)$ with $Q_Z = Q_X = p$ and $\lambda_{11} = t \in [0, p]$, Eve's single-round reduced state given Alice's $Z$-outcome $x \in \{0, 1\}$ is the direct sum
   $$\rho_E^{(x)}(p, t) = (1 - p)\,|\psi_0^{(x)}\rangle\langle\psi_0^{(x)}| \oplus p\,|\psi_1^{(x)}\rangle\langle\psi_1^{(x)}|,$$
   with $|\psi_0^{(x)}\rangle = \sqrt{\frac{1-2p+t}{1-p}}|0\rangle + (-1)^x\sqrt{\frac{p-t}{1-p}}|1\rangle$ and $|\psi_1^{(x)}\rangle = \sqrt{\frac{p-t}{p}}|0\rangle + (-1)^x\sqrt{\frac{t}{p}}|1\rangle$. Forming the two unit vectors $|\Psi^{(x)}\rangle = \sqrt{1-p}\,|\psi_0^{(x)}\rangle|0\rangle + \sqrt{p}\,|\psi_1^{(x)}\rangle|1\rangle \in \mathbb{C}^2 \otimes \mathbb{C}^2$, their inner product is
   $$\langle \Psi^{(0)} | \Psi^{(1)} \rangle = (1 - p)\frac{1 - 3p + 2t}{1 - p} + p\frac{p - 2t}{p} = 1 - 2p = \langle \psi^{(0)} | \psi^{(1)} \rangle,$$
   where $|\psi^{(x)}\rangle = \sqrt{1-p}|0\rangle + (-1)^x\sqrt{p}|1\rangle$ are Eve's pure states at $t = p^2$. Hence there exists an isometry $V_{p,t} : \mathbb{C}^2 \to \mathbb{C}^2 \otimes \mathbb{C}^2$ with $V_{p,t}|\psi^{(x)}\rangle = |\Psi^{(x)}\rangle$. Composing with flag-qubit dephasing $\mathcal{D}$ gives a single-round CPTP map $\mathcal{E}_{p,t}(\cdot) = \mathcal{D}(V_{p,t}(\cdot)V_{p,t}^\dagger)$ satisfying $\mathcal{E}_{p,t}(|\psi^{(x)}\rangle\langle\psi^{(x)}|) = \rho_E^{(x)}(p, t)$. By linearity, $(\mathcal{E}_{p,t}^{\otimes k})^{\otimes m}$ maps Eve's $t = p^2$ states to her general-$t$ states for every $k, m \ge 1$ and every correlated distribution $p_N$; by data processing for quantum conditional entropy, $H(V \mid U, E^{km})_{\rho(p, t)} \ge H(V \mid U, E^{km})_{\rho(p, p^2)}$ for all $t \in [0, p]$.

3. **Quantum Chernoff vs. classical Bhattacharyya criterion:**
   - **Bob's conditional entropy:** Applying $h_2(q) \le 2\sqrt{q(1-q)}$ termwise over $\vec{y} \in (\{0, 1\}^k)^m$ yields $H(V \mid U, Y^{km}) \le B_k(p)^m$, where $B_k(p) = \sum_{y \in \{0,1\}^k} \sqrt{P(Y = y \mid V_1 = 0, S = 0)\,P(Y = y \mid V_1 = 1, S = 0)}$ is enclosed from above in 145-digit `mpmath.iv` via exact integer polynomial convolution.
   - **Eve's conditional entropy:** At $t = p^2$, $\sigma_1 = Z^{\otimes k} \sigma_0 Z^{\otimes k}$ is unitarily conjugate to $\sigma_0$ with $(Z^{\otimes k})^2 = I$. Hence $\sigma_{0,u}, \sigma_{1,u}$ are unitarily equivalent to $(\sigma_0^{\otimes m}, \sigma_1^{\otimes m})$ for every outer syndrome $u$, and $s \mapsto \mathrm{Tr}(\sigma_0^s \sigma_1^{1-s})$ is convex and symmetric around $s = 1/2$, attaining its minimum over $s \in [0, 1]$ at $Q_{1/2}(\sigma_0, \sigma_1) = \mathrm{Tr}(\sigma_0^{1/2}\sigma_1^{1/2})$. Combining $H(V \mid U, E^{km}) \ge 2 P_{\mathrm{err}}(\sigma_0^{\otimes m}, \sigma_1^{\otimes m})$ (Audenaert 2014, Thm. 14) with the Quantum Chernoff Theorem (Audenaert et al. 2007; Nussbaum & Szkoła 2009, Thm. 2.2) gives $\lim_{m \to \infty} \frac{1}{m}\ln P_{\mathrm{err}}(\sigma_0^{\otimes m}, \sigma_1^{\otimes m}) = \ln Q_{1/2}(\sigma_0, \sigma_1)$. Therefore $Q_{1/2}(\sigma_0, \sigma_1) > B_k(p)$ guarantees a finite $m \ge 1$ with $H(V \mid U, E^{km}) > H(V \mid U, Y^{km})$ and hence $K_\to(p) \ge \frac{2^{1-k}}{km}(H(V \mid U, E^{km}) - H(V \mid U, Y^{km})) > 0$.

4. **Exact Schur–Weyl Krawtchouk reduction & low-rank Löwner–Heinz certification:**
   Because $p_N$ is $S_k$-invariant, $\sigma_0(p, p^2)$ and $\sigma_1(p, p^2)$ block-diagonalize under Schur–Weyl duality into spin-$J$ sectors ($J = k/2 - r$, $r = 0, \dots, \lfloor k/2 \rfloor$, dimension $d = k - 2r + 1$, multiplicity $m_r = \binom{k}{r} - \binom{k}{r-1}$) of the form $\sigma_a^{(r)} = A_a^{(r)} (A_a^{(r)})^\top$, where the Hadamard basis change $U^{(d)}_{i,c} = 2^{-(d-1)/2}\sqrt{\binom{d-1}{i}/\binom{d-1}{c}}\,K_c(i; d-1)$ is given analytically by exact integer Krawtchouk polynomials $K_c(i; d-1) \in \mathbb{Z}$.
   Dropping negligible tail sectors outside $r \in [r_{\min}, r_{\max}]$ is sound because each sector trace is non-negative. On each active sector $r$, for untrusted low-rank witness matrices $Y_0, Y_1 \in \mathbb{R}^{d \times m}$ ($m \le 18$) and symmetric $R_0, R_1 \in \mathbb{R}^{m \times m}$, `run.py` certifies in 145-digit outward-rounded `mpmath.iv` via fail-closed interval Cholesky:
   $$I_m - Y_a^\top Y_a \succ 0, \qquad R_a \succ 0, \qquad I_m - R_a H_a R_a \succ 0 \qquad (a \in \{0, 1\}),$$
   where $B_a = A_a^{(r)} Y_a$ (computed via certified exact-integer fixed-point arithmetic against $K_c(i; d-1)$), $H_a = B_a^\top B_a$, and $K = B_0^\top B_1$. Setting $S_a = B_a R_a B_a^\top \succeq 0$ gives $S_a^2 = B_a (R_a H_a R_a) B_a^\top \preceq B_a B_a^\top = A_a^{(r)} (Y_a Y_a^\top) (A_a^{(r)})^\top \preceq \sigma_a^{(r)}$. By the Löwner–Heinz theorem (Heinz 1951), $0 \preceq S_a \preceq (\sigma_a^{(r)})^{1/2}$, and hence
   $$\mathrm{Tr}\!\bigl((\sigma_0^{(r)})^{1/2}(\sigma_1^{(r)})^{1/2}\bigr) \ge \mathrm{Tr}(S_0 S_1) = \mathrm{Tr}(R_0 K R_1 K^\top).$$
   Summing over the $75$ active sectors at $k = 260$, $p = 13303/100000$ certifies $Q_{1/2}^{\mathrm{lb}} - B_k^{\mathrm{ub}} > 7.5 \times 10^{-8} > 0$.

### 2.2 Upper Bound ($p^* \le 1464466094067263/10^{16}$)

`run.py` constructs the explicit $8 \times 8$ 3-qubit Bell-twirled $Y$-equator phase-covariant $1 \to 2$ cloner state $\rho_{ABB'}$ (Moroder–Curty–Lütkenhaus 2006) in **100% exact algebraic arithmetic over $\mathbb{Q}(\sqrt{2}, i)$** (exact `Fraction` 4-tuples) and verifies by exact equality (`==`) normalization, $B \leftrightarrow B'$ swap symmetry, and Bell-diagonality of $\rho_{AB}$ with $e_X = e_Z = (2 - \sqrt{2})/4 < 1464466094067263/10^{16}$ (verified via exact integer squaring).

---

## 3. Reproducibility & Verification

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I run.py` (stdlib + `numpy` + `mpmath`; zero `scipy`; zero network; zero `assert` guards so `python3 -O -I run.py` enforces all checks).
- **Measured Performance:** `96.86 s` wall time (`95.40 s` user) on 1 CPU core; `136.2 MB` peak RSS (`75.1 MB` peak memory footprint).
- **Startup Diagnostic Self-Tests:** Verifies exact Krawtchouk orthogonality $(U^{(6)})^\top U^{(6)} = I_6$ in 50-digit `mpmath.iv` and runs a numerical regression check comparing the Schur–Weyl Löwner–Heinz lower bound against brute-force $2^5 \times 2^5$ density-matrix diagonalization at $k = 5$ (diagnostic regression check only; the main proof does not depend on this floating-point eigendecomposition).
- **Independent Verification:** Independently audited and reproduced by an AI reviewer (ChatGPT, OpenAI) via a separate alternative verifier using exact integer Krawtchouk recurrence, 145-digit interval sector factors, exact integer midpoint-radius matrix products, exact integer Gershgorin positive-definiteness certificates (replacing interval Cholesky), and exact integer square-root bounds for $B_{260}$ across all 75/75 active sectors under `python3 -O`, independently confirming $C_{260} - B_{260} \approx 7.5415 \times 10^{-8} > 75/10^9 > 0$.
- **Blind Fault-Injection Validation (4/4 caught under `python3 -O -I`):**
  1. Tightening the lower bound by $+10^{-5}$ (`13304/100000`) is rejected by the `mpmath.iv` Chernoff gap guard.
  2. Tightening the upper bound by $-10^{-16}$ (`1464466094067262/10^16`) is rejected by the exact integer squaring guard.
  3. Disabling ferromagnetic correlation ($a_2 = 0$) at $p = 13303/100000$ is rejected by the Chernoff gap guard.
  4. Scaling witness $Y_0$ by $1.01$ (violating $Y_0^\top Y_0 \preceq I_m$) is immediately rejected by the fail-closed interval Cholesky guard on $I_m - Y_0^\top Y_0$.
- **AI-Assistance Disclosure:** Developed with assistance from Antigravity / Gemini for the correlated preprocessing protocol design, Schur–Weyl Krawtchouk reduction, low-rank Löwner–Heinz interval-Cholesky certifier, and exact algebraic cloner implementation, and independently audited and reproduced with an alternative exact-integer Gershgorin verifier (ChatGPT / OpenAI); both endpoints are deterministically certified from scratch by `run.py`.

---

## References

1. C. H. Bennett and G. Brassard, "Quantum cryptography: Public key distribution and coin tossing," in *Proceedings of the IEEE International Conference on Computers, Systems and Signal Processing*, Bangalore, India, pp. 175–179, 1984 (reprinted in *Theoretical Computer Science*, vol. 560, pp. 7–11, 2014; DOI: `10.1016/j.tcs.2014.05.025`).
2. P. W. Shor and J. Preskill, "Simple proof of security of the BB84 quantum key distribution protocol," *Physical Review Letters*, vol. 85, no. 2, pp. 441–444, Jul. 2000 (DOI: `10.1103/PhysRevLett.85.441`).
3. R. Renner, N. Gisin, and B. Kraus, "Information-theoretic security proof for quantum-key-distribution protocols," *Physical Review A*, vol. 72, no. 1, 012332, Jul. 2005 (DOI: `10.1103/PhysRevA.72.012332`).
4. T. Moroder, M. Curty, and N. Lütkenhaus, "One-way quantum key distribution: Simple upper bound on the secret key rate," *Physical Review A*, vol. 74, no. 5, 052301, Nov. 2006 (DOI: `10.1103/PhysRevA.74.052301`).
5. G. Smith, J. M. Renes, and J. A. Smolin, "Structured codes improve the Bennett–Brassard-84 quantum key rate," *Physical Review Letters*, vol. 100, no. 17, 170502, May 2008 (DOI: `10.1103/PhysRevLett.100.170502`).
6. O. Kern and J. M. Renes, "Improved one-way rates for BB84 and 6-state protocols," *Quantum Information and Computation*, vol. 8, no. 8–9, pp. 756–772, 2008 (DOI: `10.26421/QIC8.8-9-6`).
7. K. M. R. Audenaert, J. Calsamiglia, R. Muñoz-Tapia, E. Bagán, Ll. Masanes, A. Acín, and F. Verstraete, "Discriminating states: The quantum Chernoff bound," *Physical Review Letters*, vol. 98, no. 16, 160501, Apr. 2007 (DOI: `10.1103/PhysRevLett.98.160501`).
8. M. Nussbaum and A. Szkoła, "The Chernoff lower bound for symmetric quantum hypothesis testing," *The Annals of Statistics*, vol. 37, no. 2, pp. 1040–1057, Apr. 2009 (DOI: `10.1214/08-AOS593`).
9. K. M. R. Audenaert, "Quantum skew divergence," *Journal of Mathematical Physics*, vol. 55, no. 11, 112202, Nov. 2014 (DOI: `10.1063/1.4901039`).
10. E. Heinz, "Beiträge zur Störungstheorie der Spektralzerlegung," *Mathematische Annalen*, vol. 123, pp. 415–438, 1951 (DOI: `10.1007/BF02054965`).
11. D. Titov, Physics Commons Issues #228 (Dec 4, 2026) and #231 (Dec 5, 2026), `OpenRSI-Foundation/physics-commons`.
