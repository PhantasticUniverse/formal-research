# Certified Lower Bound $p_c \ge 0.6389$ for 2D Oriented Bond Percolation on the Square Lattice

**Problem:** `oriented-bond-percolation-threshold-square-lattice`  
**Certified Result:** $p_c \in \left[\frac{6389}{10000},\; \frac{2}{3}\right] = [0.6389,\; 0.666666\ldots]$  
**Authoring & Verification Date:** 2026-12-07  

---

## 1. Summary of Result

For two-dimensional oriented bond percolation on the square lattice (numerical estimate $p_c \approx 0.644700185$), we rigorously certify

$$p_c \in \left[\frac{6389}{10000},\; \frac{2}{3}\right].$$

| Reference | Lower Bound | Upper Bound | Interval Width |
|---|---|---|---|
| Couronné (2023) + Liggett (1995) | $0.636893$ | $2/3 \approx 0.666667$ | $0.029774$ |
| **This work (`PhantasticUniverse-1`)** | **$6389/10000 = 0.6389$** | **$2/3 \approx 0.666667$** | **$0.027767$** |

The lower bound strictly improves the strongest published rigorous lower bound identified in our literature review—Couronné (2023; published 2025, $0.636893$)—by **$+0.002007$** (cutting the remaining lower gap to the numerical estimate $p_c \approx 0.644700$ by **25.7%**), certified in a **7.6 KB zero-blob `run.py`** that executes in ~28 seconds on a single CPU core using 100% exact signed 64-bit integer arithmetic (no floating-point trust and no external interval-arithmetic dependency). The upper bound $p_c \le 2/3$ is Theorem 1.1 of T. M. Liggett (1995, *Ann. Appl. Probab.* 5(3):613–636).

---

## 2. Dominating Right-Edge Markov Chain & Lyapunov Drift Criterion

On $\{(x, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 0} : x + n \text{ even}\}$ with independent open probability $p$ on each outgoing bond $(x, n) \to (x \pm 1, n + 1)$, start from $\xi_0 = \{0, -2, -4, \dots\}$ and let $r_n = \max \xi_n$. By Durrett (1984, *Ann. Probab.* 12(4):999–1040, Section 3), the asymptotic edge speed $\alpha(p) = \lim_{n \to \infty} \mathbb{E}_p[r_n]/n$ satisfies $\alpha(p) < 0 \implies p_c \ge p$.

Fixing $k = 21$ ($2^{21} = 2{,}097{,}152$ states), we form the dominating right-edge process $\tilde{\xi}_n$ (Belitsky & Ritchie 2006) by tracking the $k$ sites $-2, -4, \dots, -2k$ relative to the rightmost wet site $\tilde{r}_n$ via $s \in \{0,1\}^k$ and forcing all sites $\le -2(k+1)$ to be wet (`1`). By attractiveness (monotonicity) of oriented bond percolation, $\tilde{r}_n \ge r_n$ identically and $\tilde{\alpha}_k(p) \ge \alpha(p)$.

If a bounded potential $H : \{0,1\}^k \to \mathbb{R}$ satisfies the uniform negative drift inequality

$$(P_p H + \Delta)(s) - H(s) = \mathbb{E}_p\bigl[H(s') + \Delta \mid s\bigr] - H(s) \le -\varepsilon < 0 \qquad \forall s \in \{0,1\}^k,$$

then telescoping expectations yields $\mathbb{E}_p[\tilde{r}_n] \le -n\varepsilon + \max H - \min H$, hence $\alpha(p) \le \tilde{\alpha}_k(p) \le -\varepsilon < 0$ and $p_c \ge p$.

---

## 3. Matrix-Free Convex-Combination Butterfly & Exact `int64` Certification

Because the $k + 2$ next-step candidate sites $y_0, \dots, y_{k+1}$ are conditionally independent given $s$ and each $y_j$ depends only on $(x_{j-1}, x_j)$, `run.py` evaluates $(P_p H + \Delta)(s)$ for all $2^{21}$ states in $O(k \cdot 2^k)$ time via a $(k+2)$-stage matrix-free butterfly (marginalizing $y_j$ while introducing $x_j$ one bit at a time).

1. **Untrusted multigrid warm-started solver:** Float64 relative value iteration is warm-started across $k = 14 \to 16 \to 18 \to 20 \to 21$ to propose a candidate discrete Poisson potential $h$ without storing any embedded certificate blob.
2. **Exact integer quantization & upward-rounded `int64` butterfly:** `run.py` quantizes $h$ to exact integers $H_{\mathrm{int}} = \mathrm{round}(2^{20} h)$ (grid scale $\mathrm{SCALE} = 2^{20}$). At $p = 6389/10000$, all transition probabilities share the exact common denominator $D = 10^8$:
   $$q_1 = p = \frac{63{,}890{,}000}{D}, \quad o_1 = 1 - p = \frac{36{,}110{,}000}{D}, \quad q_2 = 2p - p^2 = \frac{86{,}960{,}679}{D}, \quad o_2 = (1 - p)^2 = \frac{13{,}039{,}321}{D}.$$
   Every stage of the certification pass applies either the identity or the exact upward-rounded integer convex combination
   $$\mathrm{mix\_upper}(a, b; o, q) = \left\lfloor \frac{o\, a + q\, b + D - 1}{D} \right\rfloor = \left\lceil \frac{o\, a + q\, b}{D} \right\rceil,$$
   which is monotone in $(a, b)$ and satisfies $\mathrm{mix\_upper}(a, b; o, q) \ge (o\, a + q\, b) / D$ identically. Explicit `int64` overflow guards verify $(\max |g| + k + 4) D + D < 2^{62}$ before execution, and `run.py` asserts $\max_{s \in \{0,1\}^{21}} (U_{\mathrm{int}}(s) - H_{\mathrm{int}}(s)) < 0$ (achieving maximum certified integer drift $-124$ in $2^{-20}$ units, i.e., $\le -124 \cdot 2^{-20} \approx -1.18 \times 10^{-4} < 0$).

---

## 4. Reproducibility & Provenance

- **Command:** `python3 -I run.py` (Python 3.12 stdlib + `numpy` only; no network access; ~28 s on 1 CPU core, ~1.08 GiB peak RSS; prints `{"interval": ["6389/10000", "2/3"]}`).
- **AI-Assistance Disclosure:** Developed with assistance from Antigravity / Gemini for butterfly algorithm design, multigrid warm-starting, and exact integer certification scripting; all $2^{21}$ drift inequalities are independently verified from scratch in exact `int64` arithmetic by `run.py`.

---

## References

1. R. Durrett, "Oriented percolation in two dimensions," *The Annals of Probability*, vol. 12, no. 4, pp. 999–1040, Nov. 1984 (DOI: `10.1214/aop/1176993140`).
2. T. M. Liggett, "Survival of discrete time growth models, with applications to oriented percolation," *The Annals of Applied Probability*, vol. 5, no. 3, pp. 613–636, Aug. 1995 (Theorem 1.1; DOI: `10.1214/aoap/1177004698`).
3. I. Jensen, "Low-density series expansions for directed percolation: I. A new efficient algorithm with applications to the square lattice," *Journal of Physics A: Mathematical and General*, vol. 32, no. 28, pp. 5233–5249, Jul. 1999 (DOI: `10.1088/0305-4470/32/28/304`).
4. V. Belitsky and T. L. Ritchie, "Improved lower bounds for the critical probability of oriented bond percolation in two dimensions," *Journal of Statistical Physics*, vol. 122, no. 2, pp. 279–302, Jan. 2006 (DOI: `10.1007/s10955-005-8022-x`).
5. O. Couronné, "An update on lower bounds for the critical values of oriented percolation models," *Journal of Statistical Physics*, vol. 192, no. 6, article 84, 2025 (`arXiv:2308.11259`, 2023; DOI: `10.1007/s10955-025-03466-1`).
