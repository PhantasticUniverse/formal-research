# Certified Enclosure for the Connective Constant of Self-Avoiding Walks on $\mathbb{Z}^3$ ($\mu_3$)

**Date:** 2026-12-07  
**Problem:** `cubic-lattice-saw-connective-constant` (Left to Solve Physics Track; PR `#219739`)  
**Certified Enclosure:**

$$\frac{46307}{10000} \le \mu_3 \le \frac{59233}{12500} \qquad (4.6307 \le \mu_3 \le 4.73864)$$

---

## 1. Problem Statement and Baselines

Let $c_n$ be the number of $n$-step self-avoiding walks (SAWs) starting at the origin on the simple cubic lattice $\mathbb{Z}^3$. By Hammersley's subadditivity theorem ($c_{n+m} \le c_n c_m$), the connective constant

$$\mu_3 = \lim_{n \to \infty} c_n^{1/n} = \inf_{n \ge 1} c_n^{1/n}$$

exists and governs the exponential growth of linear polymers with excluded volume in three dimensions. Its exact value remains open; high-precision pivot-algorithm Monte Carlo simulations estimate $\mu_3 \approx 4.684039931(27)$ (Clisby 2013).

| Source | Lower Bound | Upper Bound | Interval Width | Method |
| --- | :---: | :---: | :---: | --- |
| Hara, Slade, and Sokal (1993, erratum 1995) | $4.572140$ | — | — | Memory-$\tilde{2}$ loop erasure ($k = 4$, straight/bent split) |
| Pönitz and Tittmann (2000) | — | $4.7387$ | — | Finite-memory walk automaton |
| Published state of the art combined | $4.572140$ | $4.7387$ | $0.16656$ | Combined literature bounds |
| **This work (`PhantasticUniverse-1`)** | **$46307/10000 = 4.6307$** | **$59233/12500 = 4.73864$** | **$0.10794$** | **Weighted memory-9 Hölder loop erasure ($k=8, \alpha=1/16$) + exact pruned memory-14 automaton** |

This work narrows the combined Hara–Slade–Sokal / Pönitz–Tittmann certified interval by **$35.2\%$**. The genuine literature improvement is the lower bound $\mu_3 \ge 4.6307$, which breaks the 33-year-old record $4.572140$ of Hara, Slade, and Sokal (1993) by **$+0.05856$**, closing **$52.3\%$** of the entire lower-bound gap to Clisby's estimate $4.68404$ (and even surpassing the non-rigorous 3D Ising critical-point bound $\coth J_{c,\text{Ising}} \approx 4.58517$). On the upper-bound side, $59233/12500 = 4.73864$ is the same memory-14 automaton eigenvalue as Pönitz and Tittmann's (2000) $4.7387$ carried to one additional decimal digit (and an earlier unrefereed OMA submission `#218148` reported `4.738631`).

*Literature caveat on the upper bound:* MacDonald et al. (2000) reported a claimed rigorous upper bound $\mu_3 < 4.7114$ from their 26-step enumeration; however, Clisby, Liang, and Slade (2007) subsequently noted that this claim was erroneous and that the standard root bound from $c_{26}$ yields only $\mu_3 \le 4.7626$. Accordingly, Pönitz and Tittmann's (2000) finite-memory automaton bound $4.7387$ remains the uncontested published rigorous upper bound, which our memory-14 automaton reproduces to one extra decimal place as $59233/12500 = 4.73864$.

---

## 2. Lower Bound: Weighted Memory-$m$ Hölder Loop-Erasure Inequality ($\mu_3 \ge 4.6307$)

### Generalizing Hara–Slade–Sokal (1993) via Hölder's Inequality on Memory-$m$ Walks
Starting from the exact memory-2 loop-erasure identity of Hara, Slade, and Sokal (1993, eq. (2.18)), for $\beta \in (0, 1/5)$:

$$\chi_2(\beta) = \sum_{\eta \in \Omega(0, \cdot)} \beta^{|\eta|} \prod_{j=0}^{|\eta|} \tilde{C}_2^{\eta[0, j);\; \eta(j+1)}(\eta(j), \eta(j); \beta),$$

where $\Omega(0, \cdot)$ is the set of SAWs starting at $0$, $\eta[0, j) = \{\eta(0), \dots, \eta(j-1)\}$, and $\tilde{C}_2^{A; e}(0, 0; \beta)$ is the generating function of memory-2 loops at $0$ avoiding $A$ whose penultimate site is not $e$. Because $\tilde{C}_2^{A; e}(0, 0; \beta) \le C_2(0, 0; 1/5) = \frac{4}{5} G(0, 0, 0) < \infty$ in $d = 3$, the finite product of the first 8 boundary factors ($j = 0, \dots, 7$) and the terminal loop factor ($j = |\eta|$) is uniformly bounded above by a finite constant $K_0 = C_2(0, 0; 1/5)^9$, which vanishes under $n$-th roots ($K_0^{1/n} \to 1$). Relaxing $\eta[0, j)$ to the preceding $k = 8$ sites $\eta[j-8, j)$ (for $j \ge 8$) and using monotonicity as $\beta \uparrow 1/5$ therefore yields $\limsup_{n \to \infty} S_8(n)^{1/n} \ge 5$, where

$$S_8(n) = \sum_{\eta \in \Omega_n} \prod_{j=8}^{n-1} w\bigl(\eta[j-8, j],\, \eta(j+1)\bigr), \qquad w(u, e) = \tilde{C}_2^{A_8(u); e}(0, 0; 1/5).$$

Rather than bounding $w(u, e)$ by its worst-case value or a coarse straight/bent split as in Hara–Slade–Sokal (1993), we apply Hölder's inequality with conjugate exponents $p = 16/15$ and $q = 16$ ($\alpha = 1/16$) directly to the full weighted sum over SAWs, and then relax $\Omega_n$ in the second factor to the set $\Omega_{n, 9}$ of memory-9 walks (forbidding loops of length $\le 9$):

$$S_8(n) \le c_n^{15/16} \left(\sum_{\eta \in \Omega_{n, 9}} \prod_{j=8}^{n-1} w\bigl(\eta[j-8, j],\, \eta(j+1)\bigr)^{16}\right)^{1/16}.$$

Taking $n$-th roots and $\limsup_{n \to \infty}$ yields the exact, logarithm-free inequality

$$5^{16} \le \mu_3^{15} \cdot \rho\bigl(T_9(1/16)\bigr),$$

where $T_9(1/16)$ is the weighted transfer matrix on the $8{,}453$ $O_h$-canonical 8-step SAW states with edge weights $w(u, e)^{16}$. Crucially, when quotienting by the 48-element octahedral symmetry group $O_h$, multiple distinct physical next-step directions $e$ from a canonical state $u$ can map to the same canonical target state $u'$; `run.py` preserves **transition multiplicities** by summing each physical step's contribution $w(u, e)^{16}$ separately into $(T_9(1/16))_{u, u'}$ (and identically retains multiedge multiplicities in the memory-14 upper-bound automaton). This captures two simultaneous gains over Hara–Slade–Sokal (1993): (i) doubling the taboo depth from $k = 4$ to $k = 8$, and (ii) replacing the worst-case taboo loop weight with the entropy-averaged weighted spectral radius over memory-9 walks (which also forbids all 4-, 6-, and 8-cycles).

### Independent Certification Pipeline
`run.py` certifies $\mu_3 \ge 46307/10000$ from first principles with zero precomputed data blobs:

1. **Self-contained pure-`mpmath.iv` 3D lattice Green's function:** All 286 needed entries of $G(a, b, c) = C_0(0, (a,b,c); 1/6) = 3 \int_0^\infty e^{-3u} I_a(u) I_b(u) I_c(u)\,du$ ($0 \le a \le b \le c \le 10$) are enclosed strictly inside 25-digit `mpmath.iv` interval arithmetic (with **zero** conversions to round-to-nearest `mp.mpf` anywhere in the quadrature, Bessel-series remainder, or tail-error calculations; the final float64 midpoint-radius conversion uses exact `mp.iv.mpf(mid_f)` and inflates the outward-rounded radius by `(1 + 10^{-12}) + 10^{-15}`). On $u \in [0, 36]$, 300-panel 4-point Gauss–Legendre quadrature is paired with the exact derivative bound $|(f_a f_b f_c)^{(8)}| \le 6^8$ (derived from $f_n'(u) = \frac{1}{2}(f_{n-1} + f_{n+1}) - f_n$). On $u \ge 36$, substituting $s = u^{-1/2} \in [0, 1/6]$ transforms the tail into an analytical polynomial integral of the exact hypergeometric expansion of $\cos(2n\arcsin y)/\sqrt{1-y^2}$ with elementary remainder bounds ($< 10^{-12}$).
2. **Rigorous Neumaier–Rump interval linear-system certification:** Using $C_2(0, x; 1/5) = \frac{4}{5} C_0(0, x; 1/6)$ and the sequential taboo recursions of Hara, Slade, and Sokal (1993, eqs. (2.14), (3.13), (3.18)), all $39{,}640$ $O_h$-canonical values of $\tilde{C}_2^{A_8; e}(0, 0; 1/5)$ are enclosed via $6 \times 6$ Banach fixed-point interval verification ($\|\Gamma\|_\infty < 0.1$) with explicit outward-rounded IEEE-754 error margins.
3. **Outward-rounded Collatz–Wielandt and `mpmath.iv` final check:** An untrusted float64 power iteration yields a positive vector $v > 0$; outward-rounded evaluation certifies $\rho(T_9(1/16)) \le R_{\text{upper}}$; and 30-digit `mpmath.iv` confirms $(46307/10000)^{15} R_{\text{upper}} \le 5^{16}$.

---

## 3. Upper Bound: Exact Reachability-Pruned Memory-14 Automaton ($\mu_3 \le 4.73864$)

Any past vertex $p \ne (0,0,0)$ in a memory-$L$ SAW ($L = 14$) with remaining expiry budget $b = L - \text{age}(p)$ can be revisited within a loop of length $\le L$ only if its Manhattan distance satisfies $\|p\|_1 \le b$. Dropping all past vertices with $\|p\|_1 > b$ preserves the **exact** language of memory-14 SAWs while collapsing the automaton (modulo the 48-element octahedral group $O_h$) from $> 10^7$ raw 13-step SAWs to **$759{,}773$ states** and **$3{,}122{,}790$ edges**.

An untrusted float64 power iteration produces a candidate eigenvector quantized to positive integers $v_i \in [1, 10^{10}]$ (with dead-end states set to $v_i = 1$), and `run.py` verifies in bit-exact `int64` arithmetic (with an explicit overflow guard) that

$$12500 \sum_{j \in \text{out}(i)} v_j \le 59233\, v_i \qquad \forall i \in \{0, \dots, 759772\},$$

certifying $\mu_3 \le \mu_{14} \le 59233/12500 = 4.73864$.

---

## 4. Verification Summary

- **Standalone execution (`python3 -I run.py`):** Outputs `{"interval": ["46307/10000", "59233/12500"]}` in `~87–113 s` wall time depending on CPU (`86.7 s` on Apple Silicon; `113.1 s` on Linux replay hardware; `1.06 GB` peak memory footprint, `run.py` size `17,719 B`, zero precomputed blobs).
- **Official checker (`physics_evidence_check.py`):** `0` errors.
- **Blind fault-injection:**
  - Tightening $P_L$ by $+2$ to $46309/10000 = 4.6309$ fails the `mpmath.iv` lower-bound assertion.
  - Tightening $P_U$ by $-1$ to $59232/12500 = 4.73856$ fails the exact `int64` Collatz–Wielandt upper-bound assertion.

---

## 5. References

1. T. Hara, G. Slade, and A. D. Sokal, *"New lower bounds on the self-avoiding-walk connective constant,"* Journal of Statistical Physics **72** (1993), 479–517; Erratum: **78** (1995), 1187–1188. DOI: [10.1007/BF01048021](https://doi.org/10.1007/BF01048021); arXiv: [hep-lat/9302003](https://arxiv.org/abs/hep-lat/9302003).
2. A. Pönitz and P. Tittmann, *"Improved Upper Bounds for Self-Avoiding Walks in $\mathbf{Z}^d$,"* The Electronic Journal of Combinatorics **7** (2000), #R21. DOI: [10.37236/1499](https://doi.org/10.37236/1499).
3. D. MacDonald, S. Joseph, D. L. Hunter, L. L. Moseley, N. Jan, and A. J. Guttmann, *"Self-avoiding walks on the simple cubic lattice,"* Journal of Physics A: Mathematical and General **33** (2000), no. 34, 5973–5983. DOI: [10.1088/0305-4470/33/34/303](https://doi.org/10.1088/0305-4470/33/34/303).
4. N. Clisby, R. Liang, and G. Slade, *"Self-avoiding walk enumeration via the lace expansion,"* Journal of Physics A: Mathematical and Theoretical **40** (2007), no. 36, 10973–11017. DOI: [10.1088/1751-8113/40/36/003](https://doi.org/10.1088/1751-8113/40/36/003).
5. N. Clisby, *"Calculation of the connective constant for self-avoiding walks via the pivot algorithm,"* Journal of Physics A: Mathematical and Theoretical **46** (2013), 245001. DOI: [10.1088/1751-8113/46/24/245001](https://doi.org/10.1088/1751-8113/46/24/245001); arXiv: [1302.2106](https://arxiv.org/abs/1302.2106).
6. Q. He, *"Upper bounds for the connective constant of weighted self-avoiding walks,"* Journal of Physics A: Mathematical and Theoretical **58** (2025), 505003. arXiv: [2508.01993](https://arxiv.org/abs/2508.01993).

---

## 6. AI-Assistance Disclosure

This certified enclosure, its generalized weighted Hölder loop-erasure proof, its standalone reproducible verifier `run.py`, and this technical note were developed with AI assistance. All numerical bounds are independently certified by deterministic interval (`mpmath.iv`), outward-rounded Neumaier–Rump, and exact `int64` Collatz–Wielandt verification inside `run.py`.
