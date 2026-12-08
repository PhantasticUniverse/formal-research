# Certified Lower Bound $\lambda_u \ge 271/100 = 2.71$ for the Hard-Core Model on $\mathbb{Z}^2$

**Certified Enclosure:**
$$\frac{271}{100} \le \lambda_u(\mathbb{Z}^2) \le \frac{26753}{5000} \qquad \bigl(2.71 \le \lambda_u(\mathbb{Z}^2) \le 5.3506\bigr).$$

This improves the previous best rigorous lower bound $\lambda_u(\mathbb{Z}^2) \ge 2.538$ of Sinclair, Srivastava, Štefankovič, and Yin (2017) by $+0.172$, closing $13.7\%$ of the remaining gap to the conjectured critical activity $\lambda_c \approx 3.7962$. The upper endpoint $26753/5000 = 5.3506$ is the published Peierls-contour bound of Blanca, Chen, Galvin, Randall, and Tetali (2019).

---

## 1. Theorem Statement

Let $\mathcal{G}(\lambda)$ denote the set of infinite-volume Gibbs measures of the hard-core lattice gas on $\mathbb{Z}^2$ at activity $\lambda > 0$, and let
$$\lambda_u(\mathbb{Z}^2) = \sup\bigl\{\lambda > 0 : |\mathcal{G}(\lambda')| = 1 \text{ for every } \lambda' \in (0, \lambda]\bigr\}.$$

**Theorem.** *For every $\lambda' \in (0, 271/100]$, the hard-core model on $\mathbb{Z}^2$ exhibits strong spatial mixing (SSM) and therefore admits a unique infinite-volume Gibbs measure ($|\mathcal{G}(\lambda')| = 1$). Consequently, $\lambda_u(\mathbb{Z}^2) \ge 271/100 = 2.71$.*

---

## 2. Proof Architecture

The proof combines three ingredients:

### 2.1 Relative-Ordering Weitz Self-Avoiding Walk Super-Trees $M_L^{\mathrm{rel}}$

By Weitz's theorem (Weitz 2006, Theorem 3.1; Vera, Vigoda & Yang 2013, Lemma 1; Sinclair et al. 2017, Appendix A), for any choice of local neighbor orderings $\sigma = (\sigma_v)$ that depend only on the path from the root to $v$, if strong spatial mixing holds on the pruned self-avoiding walk tree $T_{\mathrm{saw}}^{\sigma}(\mathbb{Z}^2)$ rooted at the origin, then SSM (and hence Gibbs uniqueness) holds on $\mathbb{Z}^2$.

At each internal vertex $v$ reached along an incoming edge $u \to v$, there are three forward neighbors corresponding to relative turns $\mathrm{S}$ (straight), $\mathrm{L}$ (left), and $\mathrm{R}$ (right). Following Sinclair et al. (2017, Appendix A), we fix the 1-step relative ordering
$$\mathrm{L} < \mathrm{R} < \mathrm{S}.$$
Whenever a self-avoiding walk $v_0, v_1, \dots, v_m$ reaches a vertex $v_m$ adjacent to an earlier vertex $v_i$ ($i \le m - 2$), the leaf copy of $v_i$ closing the cycle $v_i \to v_{i+1} \to \dots \to v_m \to v_i$ of length $m - i + 1$ is fixed **occupied** if $v_{i+1} <_{\sigma_{v_i}} v_m$ and **unoccupied** otherwise. An occupied leaf forces its parent $v_m$ to be unoccupied, pruning the entire subtree rooted at $v_m$.

For any even integer $L \ge 4$, we construct the finite-memory branching matrix $M_L^{\mathrm{rel}}$ whose states are turn suffixes $(t_1, \dots, t_s)$ of walks avoiding self-intersections and avoiding occupied cycle-closing leaves of cycle length $\le L$, retaining the longest suffix satisfying the cutoff condition $s + \|x_s - x_0\|_1 \le L$. Pruning the oldest prefix vertex $v_i$ is sound because the cycle-length lower bound $D_i(m) := (m - i) + \|v_m - v_i\|_1$ satisfies $D_i(m + 1) \ge D_i(m)$ at every forward step (each step increases $m - i$ by $+1$ and changes $\|v_m - v_i\|_1$ by $\pm 1$), so once $D_i(m) > L$, the vertex $v_i$ can never participate in a future cycle of length $\le L$. Every state—including $0$-child leaf states—is preserved (no dead-end pruning), and the four subtrees rooted at the four children of the origin in $T_{\mathrm{saw}}^{\sigma}(\mathbb{Z}^2)$ each belong to the tree family $\mathcal{F}_{\le M_L^{\mathrm{rel}}}$ (cycles closing at the origin only prune further, never adding vertices). Exact bisimulation partition refinement (Vera, Vigoda & Yang 2013, Definition 4 & Lemma 3) reduces $M_L^{\mathrm{rel}}$ to a minimal matrix $B_L$ satisfying $\mathcal{F}_{\le B_L} = \mathcal{F}_{\le M_L^{\mathrm{rel}}}$; `run.py` independently re-verifies Definition 4 row-by-row for every raw state.

| $L$ | Raw states | Bisimulation states ($B_L$) |
|---:|---:|---:|
| 6 | 69 | 16 |
| 8 | 275 | 86 |
| 10 | 1,097 | 296 |
| 12 | 4,509 | 1,136 |
| 14 | 19,279 | 4,525 |

### 2.2 Continuous-Activity Contraction Principle (Vera–Vigoda–Yang Lemma 2)

For a branching matrix $B$ with types $i \in \{0, \dots, k-1\}$ and child multisets $B_i$ (each of size $d_i \le 3$), Lemma 2 of Vera, Vigoda, and Yang (2013) states that if there exist positive, bounded, integrable functions $\Psi_i : [1/(1+\lambda'), 1] \to (0, \infty)$ and a constant $\gamma < 1$ such that for every type $i$ and every $(\alpha_w)_{w \in B_i} \in [1/(1+\lambda'), 1]^{d_i}$,
$$(1 - \alpha_i) \sum_{w \in B_i} \Psi_{t(w)}(\alpha_w) \le \gamma \, \Psi_i(\alpha_i), \qquad \alpha_i = \frac{1}{1 + \lambda' \prod_{w \in B_i} \alpha_w},$$
then WSM holds uniformly with rate $\gamma$ for every subtree $T \in \mathcal{F}_{\le B}$ (since deleting any child $w$ sets $\alpha_w = 1 \in [1/(1+\lambda'), 1]$ and drops its positive term $\Psi_{t(w)}(1)$ from the sum). Hence SSM holds on every child subtree of the origin, and by smoothness of the root recurrence $\alpha_0 = (1 + \lambda' \prod_{r=1}^4 \alpha_{c_r})^{-1}$ on $[1/(1+\lambda'), 1]^4$, SSM and uniqueness hold on $\mathbb{Z}^2$ at $\lambda'$.

**Base regime $\lambda' \in (0, 1/3]$.** Taking $\Psi_i \equiv 1$ for all $i$ gives, since $d_i \le 3$ and $\alpha_i \ge (1 + \lambda')^{-1}$,
$$(1 - \alpha_i) \sum_{w \in B_i} 1 \le \frac{3\lambda'}{1 + \lambda'} \le \frac{3}{4} < 1.$$

### 2.3 Log-Space Max-Plus Convolution and Rigorous Interval Certification

To certify an entire continuous interval $\lambda' \in [\lambda_{\mathrm{lo}}, \lambda_{\mathrm{hi}}] \subset [1/3, 271/100]$ simultaneously, set $u_w = -\ln \alpha_w \in [0, U]$ with $U = \ln(1 + \lambda_{\mathrm{hi}})$, and partition $[0, U]$ into $G$ uniform bins $I_b = [b h, (b+1) h)$ ($h = U/G$, last bin closed at $U$). We take $\Psi_i$ to be piecewise-constant with strictly positive integer values $C_{i, b} \in \mathbb{Z}_{>0}$ on bin $I_b$.

If $u_j \in I_{b_j}$ for $j = 1, \dots, d_i$ and $B = \sum_{j=1}^{d_i} b_j$, then the log-product $s = \sum_{j=1}^{d_i} u_j$ lies in $[B h, (B + d_i) h]$, so
$$u_i = \ln\!\left(1 + \lambda' e^{-s}\right) \in \bigl[\ln\!\left(1 + \lambda_{\mathrm{lo}} e^{-(B + d_i) h}\right),\; \ln\!\left(1 + \lambda_{\mathrm{hi}} e^{-B h}\right)\bigr],$$
and for any target bin $b_0$ intersecting this $u_i$-interval,
$$1 - \alpha_i \le \min\!\left(1 - e^{-(b_0 + 1) h},\; 1 - \frac{1}{1 + \lambda_{\mathrm{hi}} e^{-B h}}\right) =: F_{\mathrm{up}}(B, b_0).$$
Crucially, the worst-case child sum depends on $(b_1, \dots, b_{d_i})$ **only through their sum $B$**:
$$M_i[B] := \max_{b_1 + \dots + b_{d_i} = B} \sum_{j=1}^{d_i} C_{t(j), b_j},$$
which is computed **exactly** in $O(G^2)$ integer operations via two 1D max-plus convolutions (reducing the $O(G^3)$ constraint count of Vera–Vigoda–Yang Theorem 4 by a factor of $G$ with zero relaxation loss relative to grouping the chosen binwise constraints).

In `run.py`, a heuristic floating-point max-plus Perron–Frobenius iteration proposes a candidate potential $\Psi$, which is then quantized to positive integers $C_{i, b}$ and **independently verified** in **transcendental-free pure integer arithmetic** (zero `mpmath`, zero floating-point trust):
1. Set $r := e^{-h} = (1 + \lambda_{\mathrm{hi}})^{-1/G} \in (0, 1)$, so every bin $I_b$ in $u$-space is $\alpha \in [r^{b+1}, r^b]$ in $\alpha$-space. Writing $1 + \lambda_{\mathrm{hi}} = P/Q$, exact integer binary search encloses $r \in [r_{\mathrm{lo}} / 10^{60},\; r_{\mathrm{hi}} / 10^{60}]$ via $P \cdot r_{\mathrm{lo}}^G \le Q \cdot 10^{60 G} < P \cdot r_{\mathrm{hi}}^G$ with $r_{\mathrm{hi}} = r_{\mathrm{lo}} + 1$, and propagates all powers $r^k \in [p_{\mathrm{lo}}[k]/10^{60},\; p_{\mathrm{hi}}[k]/10^{60}]$ ($0 \le k \le 3G$) strictly via directed integer division.
2. Bin intersection ($r^{b_0}(1 + \lambda_{\mathrm{hi}} r^B) \ge 1$ and $r^{b_0+1}(1 + \lambda_{\mathrm{lo}} r^{B+d}) \le 1$) is tested conservatively in exact integers, and each $F_{\mathrm{up}}(B, b_0) = \min(1 - r^{b_0+1},\; \lambda_{\mathrm{hi}} r^B / (1 + \lambda_{\mathrm{hi}} r^B))$ is enclosed from above by an exact integer ceiling $F_{\mathrm{int}}(B, b_0) / 10^{12} \ge F_{\mathrm{up}}(B, b_0)$ via directed integer division.
3. Every $M_i[B]$ is computed in exact `int64` arithmetic: the verifier enforces $1 \le C_{i, b} \le 2 \times 10^{12}$, guaranteeing $M_i[B] \le 6 \times 10^{12} \ll 2^{63} - 1$. The strict contraction inequality $F_{\mathrm{int}}(B, b_0) \cdot M_i[B] < 10^{12} \cdot C_{i, b_0}$ is then checked in exact arbitrary-precision Python integer arithmetic for every type $i$, every bin $b_0$, and every intersecting sum $B$. Each logged $\gamma_{\max}$ is upward-rounded in exact integer arithmetic (`ceil(num * 10^6 / den) / 10^6`).

A gap-free chain of 10 exact rational intervals covers $[1/3, 271/100]$:

| Interval $[\lambda_{\mathrm{lo}}, \lambda_{\mathrm{hi}}]$ | Matrix | States | Bins $G$ | Certified $\gamma_{\max} < 1$ |
|---|---|---:|---:|---:|
| $(0, 1/3]$ | Analytic ($\Psi \equiv 1$) | — | — | $0.750000$ |
| $[1/3, 3/2]$ | $M_6^{\mathrm{rel}}$ | 16 | 32 | $0.953394$ |
| $[3/2, 11/5]$ | $M_6^{\mathrm{rel}}$ | 16 | 64 | $0.992667$ |
| $[11/5, 49/20]$ | $M_8^{\mathrm{rel}}$ | 86 | 64 | $0.998441$ |
| $[49/20, 51/20]$ | $M_{10}^{\mathrm{rel}}$ | 296 | 64 | $0.999112$ |
| $[51/20, 131/50]$ | $M_{10}^{\mathrm{rel}}$ | 296 | 256 | $0.998580$ |
| $[131/50, 133/50]$ | $M_{12}^{\mathrm{rel}}$ | 1,136 | 256 | $0.999199$ |
| $[133/50, 67/25]$ | $M_{12}^{\mathrm{rel}}$ | 1,136 | 256 | $0.998824$ |
| $[67/25, 269/100]$ | $M_{12}^{\mathrm{rel}}$ | 1,136 | 512 | $0.999131$ |
| $[269/100, 27/10]$ | $M_{12}^{\mathrm{rel}}$ | 1,136 | 512 | $0.998912$ |
| $[27/10, 271/100]$ | $M_{14}^{\mathrm{rel}}$ | 4,525 | 256 | $0.999189$ |

---

## 3. Reproducibility

Run the self-contained verifier with optimizations and isolated mode:
```bash
python3 -O -I run.py
```
- **Dependencies:** Python 3 stdlib and `numpy` (tested with `numpy==2.3.5` and `numpy==2.5.2`; zero `mpmath` or other transcendental libraries).
- **Runtime:** Machine-dependent; $\approx 118\ \mathrm{s}$ on a single core (Apple Silicon), peak RSS $\approx 206\ \mathrm{MB}$.
- **Output:** Final stdout line is `["271/100", "26753/5000"]`.
- **Fail-closed checks:** Contains zero `assert` statements; every invariant raises `RuntimeError` if violated.

---

## 4. References

1. D. Weitz, *Counting independent sets up to the tree threshold*, Proceedings of the 38th Annual ACM Symposium on Theory of Computing (STOC), pp. 140–149, 2006.
2. R. Restrepo, J. Shin, P. Tetali, E. Vigoda, and L. Yang, *Improved mixing condition on the grid for counting and sampling independent sets*, Probability Theory and Related Fields **156** (2013), 75–99.
3. J. C. Vera, E. Vigoda, and L. Yang, *Improved bounds on the phase transition for the hard-core model in 2-dimensions*, arXiv:1306.0431v2 (2014).
4. A. Sinclair, P. Srivastava, D. Štefankovič, and Y. Yin, *Spatial mixing and the connective constant: Optimal bounds*, Probability Theory and Related Fields **168** (2017), 153–197 (arXiv:1410.2595).
5. A. Blanca, Z. Chen, D. Galvin, D. Randall, and P. Tetali, *Phase coexistence for the hard-core model on $\mathbb{Z}^2$*, Combinatorics, Probability and Computing **28** (2019), 1–22 (arXiv:1611.01115v2; DOI: 10.1017/S0963548318000238).

---

*AI-assistance disclosure: This verification code, proof exposition, and numerical search were developed with AI assistance; all mathematical inequalities are independently certified by the transcendental-free pure-integer verifier in `run.py`.*
