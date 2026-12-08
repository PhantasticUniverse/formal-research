# Rigorous Enclosure of the Monomer-Dimer Entropy of the Honeycomb Lattice via Exact Godsil Path-Tree Moments and Hermite-Radau Bounds

## Claim

`claim.json` certifies the rigorous enclosure
$$0.5817003663789093 \le h_{\mathrm{hc}} \le 0.5817003663803039$$
for the monomer-dimer entropy per site $h_{\mathrm{hc}} = \lim_{L_1, L_2 \to \infty} \frac{\ln M(L_1, L_2)}{L_1 L_2}$ of the brick-wall honeycomb lattice $H(L_1, L_2)$ (monomer and dimer activities equal to $1$, natural logarithm). The certified interval has width $1.3946 \times 10^{-12}$, tightening the previous refereed bound of Abért, Csikvári, and Hubai (2015), $[0.58170036482,\; 0.58170036794]$ (width $3.12 \times 10^{-9}$), by a factor of **$2{,}237\times$** (several earlier unrefereed OMA submissions report narrower enclosures, down to $\sim 2 \times 10^{-21}$ in `#217540`), and containing the high-precision VUMPS numerical estimate $0.581700366379569$ of D.-Z. Li, J. Liu, and X. Wang (2026).

---

## 1. Exact Matching-Measure Representation and Moment Limit

Let $H(L_1, L_2)$ be the finite brick-wall honeycomb graph on $\{1, \dots, L_1\} \times \{1, \dots, L_2\}$ (maximum degree $\Delta \le 3$) and let $\mu(H(L_1, L_2), x) = \sum_{k \ge 0} (-1)^k m_k(H(L_1, L_2))\, x^{L_1 L_2 - 2k}$ be its matching polynomial, where $m_k(G)$ is the number of $k$-edge matchings of $G$ ($m_0 = 1$). By Heilmann and Lieb (1972, Theorems 4.2–4.3), all $L_1 L_2$ roots $\lambda_1, \dots, \lambda_{L_1 L_2}$ of $\mu(H(L_1, L_2), x)$ are real, symmetric ($\lambda \leftrightarrow -\lambda$), and satisfy $|\lambda_j| \le 2\sqrt{\Delta - 1} \le 2\sqrt{2}$, so $\lambda_j^2 \in [0, 8]$. Defining the empirical squared-root probability measure $\tilde\rho_{L_1, L_2} = \frac{1}{L_1 L_2}\sum_{j=1}^{L_1 L_2} \delta_{\lambda_j^2}$ supported on $[0, 8]$, the identity $\mu(H(L_1, L_2), i) = i^{L_1 L_2} M(L_1, L_2)$ gives
$$\frac{\ln M(L_1, L_2)}{L_1 L_2} = \frac{1}{L_1 L_2} \sum_{j=1}^{L_1 L_2} \ln |i - \lambda_j| = \frac{1}{2} \int_0^8 \ln(1 + t)\, d\tilde\rho_{L_1, L_2}(t).$$

The global root-distribution Stieltjes transform averages the local vertex-deletion resolvents via the exact identity
$$\frac{\mu'_G(x)}{\mu_G(x)} = \sum_{v \in V(G)} \frac{\mu_{G-v}(x)}{\mu_G(x)}$$
(see Abért, Csikvári, and Hubai 2015, Theorems 2.2–2.3). By Godsil's path-tree theorem (1981, Theorem 2.5), for any finite graph $G$ and vertex $v \in V(G)$, the expansion of $\mu_{G-v}(x)/\mu_G(x)$ at $\infty$ identifies the $r$-th moment of the local squared-root matching measure at $v$ with $(A(T_{\mathrm{saw}}(G, v))^{2r})_{v, v}$, the number of closed walks of length $2r$ starting and ending at the root $v$ in the self-avoiding walk (SAW) tree $T_{\mathrm{saw}}(G, v)$. Any such closed walk stays within graph distance $r$ of $v$. For any fixed $R \ge 0$, as $L_1, L_2 \to \infty$, the fraction of vertices of $H(L_1, L_2)$ at graph distance strictly greater than $R$ from the boundary tends to $1$, and every such interior vertex has the identical radius-$R$ neighborhood of the infinite honeycomb lattice $H_\infty$. Therefore, for every $0 \le r \le R$,
$$\lim_{L_1, L_2 \to \infty} \int_0^8 t^r \, d\tilde\rho_{L_1, L_2}(t) = M_r := \bigl(A(T_{\mathrm{saw}}(H_\infty, 0))^{2r}\bigr)_{0, 0} \in \mathbb{Z}_{>0}.$$

---

## 2. Exact Integer Computation of $M_0, \dots, M_{34}$

On any rooted tree $T$ with root $0$, the generating function $G_v(z) = \sum_{k=0}^\infty (A(T_v)^{2k})_{v, v} z^k$ of closed walks in the subtree $T_v$ rooted at $v$ satisfies the exact formal power-series identity
$$G_v(z) = \frac{1}{1 - z \sum_{u \in \mathrm{children}(v)} G_u(z)},$$
requiring only $G_v(z) \bmod z^{R - d + 1}$ at tree depth $d$. Exploiting the $D_3$ vertex stabilizer of the infinite honeycomb lattice (all $3$ neighbors of the origin are equivalent, and the $2$ remaining neighbors at depth $1$ are equivalent under edge reflection), `compute_moments_fast(34)` computes the exact arbitrary-precision integers $M_0, \dots, M_{34}$ (corresponding to moments up to degree $68$ in $x$, with $M_{34} = 49{,}164{,}135{,}054{,}974{,}044{,}987{,}546{,}725{,}729$). A startup self-test (`startup_self_test`) cross-checks the symmetry-reduced implementation bit-for-bit against an unsymmetrized reference DFS at $R = 12$ and verifies Godsil's path-tree identity on the single hexagon $C_6$.

---

## 3. Hermite-Radau Polynomial Bounds on $[0, 8]$

Let $f(t) = \frac{1}{2}\ln(1 + t)$ on $[0, 8]$. Its derivatives $f^{(n)}(t) = \frac{(-1)^{n-1}(n-1)!}{2(1+t)^n}$ satisfy $f^{(2m+1)}(t) > 0$ for all $t \in [0, 8]$ and every integer $m \ge 0$. Set $R = 2m = 34$ ($m = 17$):

- **Lower Bound ($Q$):** For *any* $m$ distinct interior nodes $0 < x_1 < \dots < x_m < 8$, let $Q(t) = \sum_{j=0}^{2m} q_j t^j$ be the unique degree-$2m$ Hermite interpolant matching $Q(0) = f(0)$ and $Q(x_j) = f(x_j)$, $Q'(x_j) = f'(x_j)$ for $1 \le j \le m$. By the Hermite interpolation remainder theorem, for every $t \in [0, 8]$ there exists $\xi \in (0, 8)$ such that
  $$f(t) - Q(t) = \frac{f^{(2m+1)}(\xi)}{(2m+1)!}\, t \prod_{j=1}^m (t - x_j)^2 \ge 0.$$
  Hence $Q(t) \le f(t)$ everywhere on $[0, 8]$.
- **Upper Bound ($P_8$):** Similarly, for *any* $m$ distinct interior nodes $0 < y_1 < \dots < y_m < 8$, let $P_8(t) = \sum_{j=0}^{2m} p_j t^j$ be the unique degree-$2m$ Hermite interpolant matching $P_8(8) = f(8)$ and $P_8(y_j) = f(y_j)$, $P_8'(y_j) = f'(y_j)$ for $1 \le j \le m$. Then for every $t \in [0, 8]$ there exists $\xi \in (0, 8)$ such that
  $$f(t) - P_8(t) = \frac{f^{(2m+1)}(\xi)}{(2m+1)!}\, (t - 8) \prod_{j=1}^m (t - y_j)^2 \le 0.$$
  Hence $f(t) \le P_8(t)$ everywhere on $[0, 8]$.

Integrating $Q(t) \le f(t) \le P_8(t)$ against $\tilde\rho_{L_1, L_2}$ on $[0, 8]$ and taking $L_1, L_2 \to \infty$ (a finite linear combination of the $R + 1$ moment limits $M_0, \dots, M_R$) gives
$$\sum_{j=0}^R q_j M_j \;\le\; h_{\mathrm{hc}} \;\le\; \sum_{j=0}^R p_j M_j.$$

Crucially, **rigor does not depend on the accuracy of the quadrature nodes**: approximate Gauss-Radau nodes for the measures $t\,d\tilde\rho$ and $(8 - t)\,d\tilde\rho$ are computed via the Chebyshev algorithm at 120-digit precision (`mp.mp.dps = 120`) purely to optimize tightness, then verified in exact `fractions.Fraction` arithmetic to lie strictly ordered inside $(0, 8)$ as exact dyadic points.

---

## 4. Error Analysis and Reproducibility

- **Exact Integer Moments:** $M_0, \dots, M_{34}$ are computed in exact unbounded Python `int` arithmetic (zero rounding error).
- **Interval Evaluation:** Newton divided differences, monomial conversion, and the inner products $\sum q_j M_j$ and $\sum p_j M_j$ are evaluated in 120-digit `mpmath.iv` interval arithmetic (`mp.iv.dps = 120`) with fail-closed finiteness and ordering guards (`check_iv`). The resulting interval roundoff widths are $1.20 \times 10^{-97}$ (lower bound) and $7.13 \times 10^{-87}$ (upper bound) — over 74 orders of magnitude smaller than the certified interval width $1.3946 \times 10^{-12}$.
- **Exact Directed Output Formatting:** The outward `mp.iv` endpoints are converted to exact `fractions.Fraction` values (`mpf_to_fraction`) and formatted to 16 decimal places via exact integer floor/ceiling division (`format_directed_dec`) with explicit fail-closed `RuntimeError` containment guards (active even under `python3 -O`).
- **Independent Verification:** Independently reproduced by an AI reviewer (ChatGPT, OpenAI) via a separate C++ bipartite-coordinate SAW-tree enumerator (matching all 35 exact integer moments $M_0, \dots, M_{34}$ verbatim) and an independent pure-rational Hermite–Radau verifier (confirming exact rational containment inside the claimed interval without `mpmath.iv`).
- **Runtime & Resources:** `python3 -I run.py` (Python 3.12+, stdlib + `mpmath`, no network, single core) completes in **310.04 s** real time (**18.55 MB** peak memory footprint, **22.09 MB** max RSS) and prints `{"interval": ["0.5817003663789093", "0.5817003663803039"]}` on its final stdout line, matching `claim.json` verbatim.

---

## References

- O. J. Heilmann and E. H. Lieb, *Theory of monomer-dimer systems*, Communications in Mathematical Physics **25** (1972), 190–232, DOI: `10.1007/BF01877590`.
- C. D. Godsil, *Matchings and walks in graphs*, Journal of Graph Theory **5** (1981), 285–297, DOI: `10.1002/jgt.3190050310`.
- M. Abért, P. Csikvári, and T. Hubai, *Matching measure, Benjamini-Schramm convergence and the monomer-dimer free energy*, Journal of Statistical Physics **161** (2015), 16–34, DOI: `10.1007/s10955-015-1309-7` (arXiv:1405.6740).
- J. Colbois, K. Hofhuis, Z. Luo, X. Wang, A. Hrabec, L. J. Heyderman, and F. Mila, *Artificial out-of-plane Ising antiferromagnet on the kagome lattice with very small farther-neighbor couplings*, Physical Review B **104** (2021), 024418, DOI: `10.1103/PhysRevB.104.024418`.
- D.-Z. Li, J. Liu, and X. Wang, *Tensor network investigation of the monomer-dimer model on the honeycomb lattice*, arXiv:2609.07899 (2026).

*AI-assistance disclosure: Developed and verified with AI coding assistance (Antigravity/Gemini) and independently audited and reproduced with a separate C++ moment enumerator and pure-rational Hermite verifier (ChatGPT/OpenAI); all exact integer moments, symmetry cross-checks, and 120-digit interval Hermite-Radau bounds are deterministically computed and verified by `run.py`.*
