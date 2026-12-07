# Certified Two-Sided Enclosure for the BB84 One-Way Error Threshold $p^*$

**Problem:** `bb84-one-way-error-threshold` ([PR #219580](https://github.com/lefttosolve2/open-math-agents/pull/219580))  
**Certified Result:** $p^* \in \left[\frac{1311510107076601}{10^{16}},\; \frac{1464466094067263}{10^{16}}\right] = [0.1311510107076601,\; 0.1464466094067263]$  
**Authoring & Verification Date:** 2026-12-07  

---

## 1. Summary of Result

For the asymptotic one-way secret-key error threshold $p^* = \sup\{p \in [0, 1/2] : r(p) > 0\}$ of symmetric BB84, we provide an **independent two-sided reproducible certification** combining 80-digit outward-rounded interval arithmetic (`mpmath.iv`) for the lower bound with 100% exact algebraic arithmetic over $\mathbb{Q}(\sqrt{2}, i)$ for the upper bound:

$$p^* \in \left[\frac{1311510107076601}{10^{16}},\; \frac{1464466094067263}{10^{16}}\right] \qquad (\text{width } 0.0152955987).$$

| Reference | Lower Bound | Upper Bound | Interval Width |
|---|---|---|---|
| Refereed literature (Kern–Renes 2008 + Moroder–Curty–Lütkenhaus 2006) | $0.129379$ | $0.14644661$ | $0.017068$ |
| Physics Commons PC-250 checker-certified (Dec 2026) | $0.13011$ | $0.14644661$ | $0.016337$ |
| Denis Titov (Physics Commons #228, Dec 4, 2026; analytical limiting root) | $0.13115101$ | — | — |
| **This work (`PhantasticUniverse-1`, independent certification)** | **$0.1311510107076601$** | **$0.1464466094067263$** | **$0.01529560$** |

*(Priority attribution: Denis Titov independently derived the same `13.115101%` limiting threshold via the cubic $1 + b - 3b^2 - b^3 = 0$, $b = 2\sqrt{p(1-p)}$, in Physics Commons issue #228 on Dec 4, 2026, and subsequently proposed correlated preprocessing in #231. Our contribution is an independent, self-contained, reproducible two-sided certification exceeding the prior checker-certified `13.011%` benchmark.)*

---

## 2. Method & Independent Certification Scheme

### 2.1 Lower Bound ($p^* \ge 0.1311510107076601$)
Using noisy preprocessing $q = (1 - \delta)/2$ ($\delta = 10^{-9}$) followed by an $m$-bit repetition (cat) code (Smith–Renes–Smolin 2008; Kern–Renes 2008):
1. **Reduction to $t = p^2$:** By the data-processing lemma of Smith–Renes–Smolin (2008) / Kern–Renes (2008, eqs. 17–18), Eve's Holevo information is maximized over all admissible Bell-diagonal states $t \in [0, p]$ at $t = p^2$, where Eve's states are $\rho_{pq}^{\otimes m}$ and $(Z\rho_{pq}Z)^{\otimes m}$.
2. **Bob's error entropy:** Applying $H_2(x) \le 2\sqrt{x(1-x)}$ termwise gives $H(V \mid U Y^m) \le (2\sqrt{\tilde p(1-\tilde p)})^m$ with $\tilde p = p(1-q) + (1-p)q$.
3. **Eve's conditional entropy:** Combining $H(V \mid U E^m) = 1 - \chi(\sigma_0, \sigma_1) \ge 1 - \frac{1}{2}\|\sigma_0 - \sigma_1\|_1 = 2 P_{\mathrm{err}}^{\mathrm{Helstrom}}(\sigma_0, \sigma_1)$ (Audenaert 2014, Theorem 14) with the Quantum Chernoff lower bound (Audenaert et al. 2007; Nussbaum & Szkoła 2009, Theorem 2.2, eq. (10)) and Chebyshev's inequality on the Chernoff-tilted log-likelihood ratio yields the explicit finite-length bound $H(V \mid U E^m) \ge \frac{3}{8} Q_{1/2}(\rho_{pq}, Z\rho_{pq}Z)^m e^{-8\sqrt{m}}$ whenever $\lambda_+/\lambda_- < 8$.
4. **80-digit `mpmath.iv` verification & explicit finite witness $m = 10^{72}$:** `run.py` evaluates $Q_{1/2}(\rho_{pq}, Z\rho_{pq}Z) - 2\sqrt{\tilde p(1-\tilde p)} > 1.04 \times 10^{-34} > 0$ directly from the explicit $2 \times 2$ matrix square root in 80-digit `mpmath.iv`, verifies $\lambda_+/\lambda_- < 8$, and certifies $m \log(Q_{1/2}/B) - 8\sqrt{m} - \log(8/3) > 0$ at the explicit finite repetition-code length $m = 10^{72}$ at $p = 1311510107076601/10^{16}$, $\delta = 10^{-9}$.

### 2.2 Upper Bound ($p^* \le 0.1464466094067263$)
`run.py` constructs the explicit $8 \times 8$ 3-qubit Bell-twirled $Y$-equator phase-covariant $1 \to 2$ cloner state $\rho_{ABB'}$ in **exact algebraic arithmetic over $\mathbb{Q}(\sqrt{2}, i)$** (exact `Fraction` 4-tuples, zero interval-equality ambiguity) and proves by exact equality (`==`): normalization $\langle\psi_y|\psi_y\rangle = 1$ (hence $\rho_{ABB'} = \frac{1}{4}\sum_P |v_P\rangle\langle v_P|$ is PSD with trace $1$), exact $B \leftrightarrow B'$ swap symmetry, and exact Bell-diagonality $\rho_{AB}^{\mathrm{Bell}} = \mathrm{diag}\!\bigl(\frac{3+2\sqrt{2}}{8}, \frac{1}{8}, \frac{3-2\sqrt{2}}{8}, \frac{1}{8}\bigr)$ with $e_X = e_Z = \frac{2-\sqrt{2}}{4} < 1464466094067263/10^{16}$ (verified by exact integer squaring). Mixing with $I_8/8$ extends the symmetric-extension attack to all $p \ge u$, proving $p^* \le u$.

---

## 3. Reproducibility & Provenance

- **Command:** `python3 -I run.py` (Python 3.12 stdlib + `mpmath`; no network access; ~10 KB zero-blob script; ~0.05 s on 1 CPU core; prints `{"interval": ["1311510107076601/10000000000000000", "1464466094067263/10000000000000000"]}`).
- **Blind Fault-Injection Validation (2/2 caught at 16th-decimal-place sharpness):**
  - Tightening the lower bound by $+10^{-16}$ (`1311510107076602/10^16`) is rejected by the 80-digit `mpmath.iv` Chernoff gap assertion.
  - Tightening the upper bound by $-10^{-16}$ (`1464466094067262/10^16`) is rejected by the exact integer squaring assertion.
- **AI-Assistance Disclosure:** Developed with assistance from Antigravity / Gemini for Quantum Chernoff derivation, explicit cloner construction, and interval/algebraic verification scripting; both endpoints are independently certified from scratch by `run.py`.

---

## References

1. C. H. Bennett and G. Brassard, "Quantum cryptography: Public key distribution and coin tossing," in *Proceedings of the IEEE International Conference on Computers, Systems and Signal Processing*, Bangalore, India, pp. 175–179, 1984 (reprinted in *Theoretical Computer Science*, vol. 560, pp. 7–11, 2014; DOI: `10.1016/j.tcs.2014.05.025`).
2. P. W. Shor and J. Preskill, "Simple proof of security of the BB84 quantum key distribution protocol," *Physical Review Letters*, vol. 85, no. 2, pp. 441–444, Jul. 2000 (DOI: `10.1103/PhysRevLett.85.441`).
3. R. Renner, N. Gisin, and B. Kraus, "Information-theoretic security proof for quantum-key-distribution protocols," *Physical Review A*, vol. 72, no. 1, 012332, Jul. 2005 (DOI: `10.1103/PhysRevA.72.012332`).
4. T. Moroder, M. Curty, and N. Lütkenhaus, "One-way quantum key distribution: Simple upper bound on the secret key rate," *Physical Review A*, vol. 74, no. 5, 052301, Nov. 2006 (`arXiv:quant-ph/0603270`; DOI: `10.1103/PhysRevA.74.052301`).
5. G. Smith, J. M. Renes, and J. A. Smolin, "Structured codes improve the Bennett–Brassard-84 quantum key rate," *Physical Review Letters*, vol. 100, no. 17, 170502, May 2008 (DOI: `10.1103/PhysRevLett.100.170502`).
6. O. Kern and J. M. Renes, "Improved one-way rates for BB84 and 6-state protocols," *Quantum Information and Computation*, vol. 8, no. 8–9, pp. 756–772, 2008 (DOI: `10.26421/QIC8.8-9-6`).
7. K. M. R. Audenaert, J. Calsamiglia, R. Muñoz-Tapia, E. Bagán, Ll. Masanes, A. Acín, and F. Verstraete, "Discriminating states: The quantum Chernoff bound," *Physical Review Letters*, vol. 98, no. 16, 160501, Apr. 2007 (DOI: `10.1103/PhysRevLett.98.160501`).
8. M. Nussbaum and A. Szkoła, "The Chernoff lower bound for symmetric quantum hypothesis testing," *The Annals of Statistics*, vol. 37, no. 2, pp. 1040–1057, Apr. 2009 (DOI: `10.1214/08-AOS593`).
9. K. M. R. Audenaert, "Quantum skew divergence," *Journal of Mathematical Physics*, vol. 55, no. 11, 112202, Nov. 2014 (DOI: `10.1063/1.4901039`).
10. C. W. Helstrom, *Quantum Detection and Estimation Theory*, Academic Press, New York, 1976.
11. D. Titov, Physics Commons Issues #228 (Dec 4, 2026) and #231 (Dec 5, 2026), `OpenRSI-Foundation/physics-commons` (independent derivation of the $13.115101\%$ limiting threshold via $1 + b - 3b^2 - b^3 = 0$).
