# Certified Enclosure for the Hausdorff Dimension of the Classical Lorenz Attractor

## Summary

We establish a reproducible computer-assisted enclosure for the Hausdorff dimension $d = \dim_H(\Lambda)$ of the classical Lorenz attractor $\Lambda = \overline{W^u(0)}$ ($\sigma = 10$, $\rho = 28$, $\beta = 8/3$):

$$\frac{2053}{1000} \le \dim_H(\Lambda) \le \frac{2401313}{1000000}, \qquad \text{i.e., } d \in [2.053,\, 2.401313].$$

Relative to the published rigorous baseline $[2,\, 2.401313]$ (Tucker 2002; Leonov 2002; Immler 2018; Moreira, Pacifico & Romaña 2020 proving $\dim_H(\Lambda) > 2$ qualitatively), this raises the certified lower bound by $+0.053$, capturing $84.5\%$ of the numerically estimated fractal excess $\dim_H(\Lambda) - 2 \approx 0.0627$ (Viswanath 2004). It also improves on the tightest prior open submission (`#218296`, `2.03512`) by $+0.01788$.

The standalone verifier `run.py` (`58,035` bytes) executes end-to-end from first principles in `52.55 s` (`141.8 MiB` peak RSS on Apple Silicon) using only Python's standard library, `numpy`, and `mpmath`. Its only embedded external data is the exact 400-rectangle upper trapping region `coarse_results` from Fabian Immler's Isabelle/HOL Archive of Formal Proofs entry *Ordinary Differential Equations* (session `Lorenz_Approximation`, theory `Result_File_Coarse.thy`), used to certify geometric inclusion of the return image into the trapping region $N$.

---

## Baseline Comparison

| Source | Certified Lower Bound | Certified Upper Bound | Width | Notes |
| --- | --- | --- | --- | --- |
| Tucker (2002) / Immler (2018) / Leonov (2002) | `2` | `2.401313` (`d_L(0) = 2.40131276358...`) | `0.401313` | Trapping region + global Lyapunov dimension |
| Moreira, Pacifico & Romaña (2020) | $> 2$ (qualitative) | — | — | Hyperbolic horseshoes inside geometric Lorenz attractors |
| Prior tightest open submission (`#218296`) | `2.03512` | `2.401313` | `0.366193` | Certified Poincaré covering |
| **This work (`PhantasticUniverse-1`)** | **`2.053` (`2053/1000`)** | **`2.401313` (`2401313/1000000`)** | **`0.348313`** | **15-state SCC $E^s$-aligned Lohner QR + Immler $N$ inclusion + Liouville–Frobenius** |
| Viswanath (2004) (numerical) | $\approx 2.0627160$ | — | — | Non-rigorous numerical estimate |

---

## Mathematical Method

### 1. Stable-Aligned Poincaré Geometry, Oriented Return Map $R$, & Symmetry-Folded Map $T$

On $\Sigma = \{(x, y, z) \in \mathbb{R}^3 : z = 27\}$, the right wing $W_+ = \{y - \frac{3}{2}x < 0\}$ of the Lorenz attractor is closely tracked by the explicit dyadic cubic

$$P(x) = -\frac{89}{65536}x^3 + \frac{4437}{65536}x^2 + \frac{70577}{65536}x - \frac{307295}{65536},$$

and the strong-stable foliation $E^s$ has slope $\mathrm{d}x/\mathrm{d}y \approx -2.6$. Aligning the partition coordinate with $E^s$ via

$$u = x + \alpha y \quad (\alpha = 13/5 = 2.6 \text{ bracketed in outward-rounded float64}), \qquad v = y - P(x) \in \left[-\tfrac{1}{16},\, \tfrac{1}{16}\right],$$

eliminates the $30\times$ geometric shearing suffered by axis-aligned boxes. We construct $K = 16$ pairwise-disjoint compact Markov parallelograms $B_0, \dots, B_{15} \subset W_+$ (dyadic $u$-intervals in multiples of $1/128$) and mirror them to $W_- = \{y - \frac{3}{2}x > 0\} = S(W_+)$ via the exact Lorenz involution $S(x, y, z) = (-x, -y, z)$. On every slice of every bin (accounting for the residual $u$-leakage $|Q_{11} + \alpha Q_{21}|\, r_1$ and outward-rounded half-splits), `run.py` certifies:
- $1 + \alpha P'(x) > 0$ on $x \in [-2, 8]$, with all 16 bins and all counted return images strictly inside $x \in [-2, 8]$ (global $C^\infty$ diffeomorphism chart) and inside $[-6.5, 6.5]^2 \times \{27\}$;
- $y - \frac{3}{2}x < 0$ (strictly in $W_+$, disjoint from mirror $W_-$).

Let $R : \Sigma \setminus \Gamma \to \Sigma$ denote the oriented first-return Poincaré map to $\Sigma = \{z = 27\}$ with strictly downward crossing ($\dot z = xy - \beta z < 0$). Because Immler's diagonalizing coordinate transformation preserves $X_2 = z$, this oriented return map agrees identically with the downward-crossing first-return Poincaré map on $\{z = 27\}$ in Tucker (2002) and Immler (2018, `Sctn [0, 0, -1] (-27)` in `Lorenz_Approximation.thy`). On $\mathcal{B}_+ = \bigcup_{i=0}^{15} B_i$, we define the **symmetry-folded return map**

$$T(p) = \begin{cases} R(p) & \text{if } R(p) \in W_+, \\ S(R(p)) & \text{if } R(p) \in W_-. \end{cases}$$

**Injectivity and isometry preservation of $T$:** By ODE uniqueness and the 3-phase first-return certification below, $R$ is injective on $\mathcal{B} = \mathcal{B}_+ \cup S(\mathcal{B}_+)$ and satisfies Lorenz equivariance $S \circ R = R \circ S$. Suppose $T(p) = T(q)$ for $p, q \in \mathcal{B}_+$. If $R(p)$ and $R(q)$ lie in the same wing ($W_+$ or $W_-$), then $R(p) = R(q)$ (since $S^2 = \mathrm{id}$), whence $p = q$ by injectivity of $R$. If instead $R(p) \in W_+$ and $R(q) \in W_-$, then $R(p) = S(R(q)) = R(S(q))$, forcing $p = S(q)$ by injectivity of $R$ on $\mathcal{B}$; this is impossible because $p \in W_+$, $S(q) \in W_-$, and $W_+ \cap W_- = \emptyset$. Therefore $T$ is injective on $\mathcal{B}_+$. Moreover, $S|_\Sigma = -I_2$ is a Euclidean isometry, so $DT(p) = \pm DR(p)$ preserves $|\det DT(p)| = |\det DR(p)|$, $\|DT(p)\|_F = \|DR(p)\|_F$, and all contraction estimates.

### 2. Validated 10th-Order Lohner QR Integration, 3-Phase First Return, & Immler $N$-Inclusion

- **State & Variational QR Factoring with Neumann-Series Bounds:** Both the state enclosure $x(t) = \hat{x}(t) + Q_x r_x$ and the variational matrix $\Phi(t) = Q_v W$ are re-orthogonalized at every step ($\Delta t = 0.005$, Taylor order $10$, two-sided Taylor remainder `[dt_rem_lo, dt_rem_hi]`, outward-rounded return-time accumulation `tau_hi`), with rigorous Neumann-series QR change-of-basis bounds: for $E = Q^\top Q - I$ ($e_\infty = \|E\|_\infty < 10^{-12}$), $Q^{-1} - Q^\top = [(I + E)^{-1} - I] Q^\top$, so $\|r_{\mathrm{true}} - r_{\mathrm{approx}}\|_\infty \le \frac{e_\infty}{1 - e_\infty}\|r_{\mathrm{approx}}\|_\infty$.
- **Tight Variational Rough Enclosure:** Over each step $[0, \Delta t]$, the local variational perturbation is enclosed by $I + [-\varepsilon, \varepsilon]$ with $\varepsilon = \Delta t\, L / (1 - \Delta t\, L)$.
- **3-Phase Rough-Enclosure First-Return Certification:** At every ODE step, `run.py` checks the rigorous rough trajectory enclosure $[b_x, b_y, b_z]$:
  - Phase 0 (departure): $\mathrm{d}z/\mathrm{d}t < 0$ strictly until $z_{\mathrm{post}} < 27$;
  - Phase 1 (below $\Sigma$ / rising): whenever $b_{z,\mathrm{hi}} \ge 27$, $\mathrm{d}z/\mathrm{d}t > 0$ strictly (only upward crossing possible) until $z_{\mathrm{post}} > 27$;
  - Phase 2 (above $\Sigma$): $b_{z,\mathrm{lo}} > 27$ strictly until $b_{z,\mathrm{lo}} \le 27$ triggers the sub-stepped ($\Delta t_{\mathrm{sub}} = 0.001$) MVT flow-projected crossing (with MVT derivative enclosed on the hull of rough-enclosure and projected $x$ coordinates), certifying $\mathrm{d}z/\mathrm{d}t < 0$, strict wing separation, $|v(T(p))| < 1/16$, and $30$ directed strict covering edges $B_i \to B_j$.
- **Explicit Certified Geometric Inclusion into Immler's 800-Rectangle Trapping Region $N$:** In Fabian Immler's Isabelle/HOL AFP formalization (*Ordinary Differential Equations*, BSD License, release `Isabelle2026`, `2026-10-26`, `https://isa-afp.org/entries/Ordinary_Differential_Equations.html`; session `Lorenz_Approximation`, `Lorenz_Approximation.thy` and `Result_File_Coarse.thy` at `https://isa-afp.org/browser_info/current/AFP/Lorenz_Approximation/Result_File_Coarse.html`), the Lorenz ODE is diagonalized at the origin via the exact linear transformation
  $$x = X_0 + X_1, \qquad y = K_2 X_0 + K_3 X_1, \qquad z = X_2, \qquad K_{2,3} = \frac{9 \pm \sqrt{1201}}{20},$$
  whose inverse on $\Sigma = \{z = 27\}$ is
  $$X_0 = \left(\frac{1}{2} - \frac{9}{2\sqrt{1201}}\right) x + \frac{10}{\sqrt{1201}} y, \qquad X_1 = \left(\frac{1}{2} + \frac{9}{2\sqrt{1201}}\right) x - \frac{10}{\sqrt{1201}} y.$$
  Immler's 400 upper rectangles `coarse_results` (`Result_File_Coarse.thy`) define exact dyadic rectangles $[(x_0 - 1)/256,\, (x_1 + 1)/256] \times [(y_0 - 1)/256,\, (y_1 + 1)/256]$ (`ivl_of_resultrect` in `Result_Elements.thy`), whose union $N_+$ tiles $X_0 \in [-1130/256,\, 1270/256]$ contiguously with zero gaps and symmetrizes via `mirror_result` to the 800-rectangle $S$-symmetric trapping region $N = N_+ \cup N_-$. `run.py` embeds all 400 exact integer tuples `(x0, x1, y0, y1)`, verifies zero-gap strip contiguity and the exact eigenbasis inversion identity in 50-digit `mpmath.iv`, and certifies via adaptive refinement that **every** sub-parallelotope covering the active SCC bins satisfies both $|v(T(p))| < 1/16$ (worst-case certified enclosure $\max |v| \le 0.0380$) and strict inclusion $[X_{0,\mathrm{lo}}, X_{0,\mathrm{hi}}] \times [X_{1,\mathrm{lo}}, X_{1,\mathrm{hi}}] \subset N_+$ (minimum $X_1$-margin $+9.1 \times 10^{-5}$ across all 932 certified slices). By $S$-symmetry ($N = N_+ \cup N_-$ and $S \circ R = R \circ S$), this certifies $R(\mathcal{B}_{\mathrm{SCC}}) \subset N$.
- **Reproducible SHA-256 parity with AFP `Result_File_Coarse.html`:** The canonical newline-delimited CSV of all 400 `(x0, x1, y0, y1)` tuples parsed directly from AFP `Result_File_Coarse.html` matches `run.IMMLER_COARSE_RECTS` identically (`400/400` exact equality) with SHA-256 `1b4eefeccc0416ec44e4d9b460b3a9b88a576820bcade783afc902b6410975ae`:
  ```bash
  python3 -c 'import hashlib, html, re, urllib.request, run; t = html.unescape(re.sub(r"<[^>]+>", "", urllib.request.urlopen("https://isa-afp.org/browser_info/current/AFP/Lorenz_Approximation/Result_File_Coarse.html").read().decode()))
  r = tuple(tuple(int(x.strip("()")) for x in m) for m in re.findall(r"Result\s+(?:True|False)\s+\(ldec\s+\([^)]+\)\)\s+\(udec\s+\([^)]+\)\)\s+\(ldec\s+\([^)]+\)\)\s+\(ldec\s+\([^)]+\)\)\s+(\(?-?\d+\)?)\s+(\(?-?\d+\)?)\s+(\(?-?\d+\)?)\s+(\(?-?\d+\)?)", t))
  assert r == run.IMMLER_COARSE_RECTS and len(r) == 400; print(hashlib.sha256(("\n".join(f"{a},{b},{c},{d}" for a,b,c,d in r)+"\n").encode()).hexdigest())'
  ```

### 3. Backward-Survivor Dimension-Transfer Proof & Attractor Membership

Let $A \in \{0, 1\}^{16 \times 16}$ be the certified strict horizontal covering adjacency matrix ($30$ directed edges). `run.py` explicitly computes the directed reachability matrix of $A$, extracts its unique nontrivial strongly connected component $S_{\mathrm{SCC}} = \{0, 1, \dots, 14\}$ ($15$ states; bin $B_{15}$ has out-edge $15 \to 14$ and in-degree $0$ and is excluded), and verifies strong connectivity on all $15 \times 15$ pairs. Let $\mathcal{B}_+^{\mathrm{SCC}} = \bigcup_{i \in S_{\mathrm{SCC}}} B_i$, $\mathcal{B}_{\mathrm{SCC}} = \mathcal{B}_+^{\mathrm{SCC}} \cup S(\mathcal{B}_+^{\mathrm{SCC}})$, and $M_{\mathrm{SCC}}(s)_{ij} = A_{ij} \mu_{ij}^s$ ($i, j \in S_{\mathrm{SCC}}$), where $\mu_{ij} \le \min |\det DT| / \|DT\|_F$ is computed directly as a 50-digit `mpmath.iv` lower bound via Liouville's formula $|\det DR| = |F_z(p)/F_z(R(p))| \exp(-\frac{41}{3}\tau(p))$.

1. **Horizontal-crossing induction via continuous paths and subpaths:** Call a continuous curve $\gamma : [0, 1] \to B_i$ a *horizontal path* across $B_i$ if $u(\gamma(0)) = u_i^-$ and $u(\gamma(1)) = u_i^+$. For every certified edge $A_{ij} = 1$, `run.py` certifies that the boundary images $T(\{u = u_i^\pm\} \cap B_i)$ lie strictly on opposite sides of $[u_j^-, u_j^+]$ while $T(B_i) \subset \{|v| < 1/16\}$. Hence $T \circ \gamma$ stays strictly inside the vertical band $\{|v| < 1/16\}$ with endpoints strictly outside opposite vertical boundaries of $B_j$. By continuity and the Intermediate Value Theorem, there exists a closed subinterval $[t_0, t_1] \subseteq [0, 1]$ such that $T(\gamma([t_0, t_1])) \subseteq B_j$ and its endpoints lie on opposite vertical boundaries $u = u_j^-$ and $u = u_j^+$; reparametrizing yields a continuous horizontal path across $B_j$ contained in $B_j \cap T(B_i)$. Repeating inductively along any finite admissible backward word $\omega = (i_k, \dots, i_1, i_0)$ in $S_{\mathrm{SCC}}$ ($A_{i_m, i_{m-1}} = 1$) shows that the compact backward cylinder $C(\omega) = B_{i_0} \cap T(B_{i_1}) \cap \dots \cap T^k(B_{i_k})$ contains a continuous horizontal path across $B_{i_0}$. By the Intermediate Value Theorem, every vertical slice $\ell_{u_0} = \{u = u_0\} \cap B_{i_0}$ meets $C(\omega)$ in a nonempty compact set, and by Cantor's intersection theorem every infinite backward itinerary intersects $\ell_{u_0}$; thus the backward-survivor slice $E_\ell = \bigcap_{k \ge 0} \bigcup_{|\omega|=k} (C(\omega) \cap \ell_{u_0})$ is nonempty and compact.
2. **Attractor membership ($\mathcal{S} \subseteq \Lambda \cap \Sigma$):** Every $p \in E_\ell$ has an infinite backward $T$-orbit in $\mathcal{B}_+^{\mathrm{SCC}}$ and therefore an infinite backward $R$-orbit in $\mathcal{B}_{\mathrm{SCC}}$, so $p \in \mathcal{S} = \bigcap_{n \ge 0} R^n(\mathcal{B}_{\mathrm{SCC}})$. Because `run.py` certifies $R(\mathcal{B}_{\mathrm{SCC}}) \subset N$ and $R$ is defined everywhere on $\mathcal{B}_{\mathrm{SCC}}$ ($\mathcal{B}_{\mathrm{SCC}} \cap \Gamma = \emptyset$), every $p \in \mathcal{S}$ satisfies $p \in \bigcap_{n \ge 0} R^n(N \setminus \Gamma)$. By Immler (2018, *Journal of Automated Reasoning* **61**(1–4), 73–111, DOI `10.1007/s10817-017-9448-y`, Theorem 1, Section 8.1, & AFP `Lorenz_Approximation` lemma `lorenz_bounds_lemma_asym`), forward invariance $R(N \setminus \Gamma) \subseteq N$ and strict cone-field invariance $DR(x)\mathfrak{C}(x) \subseteq \mathfrak{C}(R(x))$ on $N$ are formally verified in Isabelle/HOL, whereas the *locally eventually onto* (l.e.o.) expansion property on $N$ is validated by Immler via a separate non-formally-verified computation (`expansion_main`, mirroring Tucker's computer-assisted proof). Combining Immler's verified forward invariance, invariant cone field, and l.e.o. property on Immler's modified trapping region $N$ with Tucker (2002, *Foundations of Computational Mathematics* **2**(1), 53–117, DOI `10.1007/s102080010018`, Proposition 5.1, Section 2.4, and Main Theorem), every unstable arc in $N$ expands across the full section under finitely many iterates of $R$, so every backward-surviving point in $\bigcap_{n \ge 0} R^n(N \setminus \Gamma)$ lies in $\overline{W^u(0)} \cap \Sigma = \Lambda \cap \Sigma$; hence $\mathcal{S} \subseteq \Lambda \cap \Sigma$. (Epistemic boundary: the l.e.o. expansion check rests on Immler's separate validated computation / Tucker's computer-assisted proof rather than Isabelle/HOL.)
3. **Uniform cylinder separation via $a_{ij} = (1 - \delta)\mu_{ij}$:** Fix $\delta \in (0, 1)$ and set $a_{ij} = (1 - \delta)\mu_{ij} \in (0, 1)$. By compactness of $\mathcal{B}_+^{\mathrm{SCC}}$, injectivity of $T$, and uniform continuity of $DT$, there exist $r_0(\delta) > 0$ such that $\|T(p) - T(q)\| \ge a_{ij}\|p - q\|$ whenever $p, q \in B_i$, $\|p - q\| \le r_0(\delta)$, and $T(p), T(q) \in B_j$; $\gamma(\delta) = \inf\{\|T(p) - T(q)\| : p, q \in \mathcal{B}_+^{\mathrm{SCC}},\, \|p - q\| \ge r_0(\delta)\} > 0$; and $c_{\mathrm{sep}} = \inf\{\|T(x) - T(y)\| : x \in B_a,\, y \in B_b,\, a \neq b\} > 0$. Let $c_0 = \min(c_{\mathrm{sep}}, r_0(\delta), \gamma(\delta)) > 0$. If $p \in C(\omega)$ and $q \in C(\omega')$ share a common backward prefix $(i_k, \dots, i_1, i_0)$ of length $k$ and diverge immediately afterwards ($i_{k+1} \neq i'_{k+1}$), set $p_m = T^{-m}(p) \in B_{i_m}$ and $q_m = T^{-m}(q) \in B_{i_m}$ for $0 \le m \le k$. Since $p_{k+1} \in B_{i_{k+1}}$ and $q_{k+1} \in B_{i'_{k+1}}$ lie in distinct bins, $\|p_k - q_k\| \ge c_{\mathrm{sep}} \ge c_0$. Inducting downward from $m = k$ to $0$: if $\|p_m - q_m\| \le r_0(\delta)$ then $\|p_{m-1} - q_{m-1}\| \ge a_{i_m, i_{m-1}} \|p_m - q_m\|$; if $\|p_m - q_m\| > r_0(\delta)$ then $\|p_{m-1} - q_{m-1}\| \ge \gamma(\delta) \ge c_0 \ge c_0 \prod_{t=m}^k a_{i_t, i_{t-1}}$ (using $a_{ij} < 1$). At $m = 0$, this gives
   $$\|p - q\| \ge c_0 \prod_{m=1}^{k} a_{i_m, i_{m-1}}.$$
4. **Weak-limit slice measure $\nu_\ell$ & stopping-time Frostman bound:** `run.py` certifies $(M_{\mathrm{SCC}}(s_0) v)_i \ge (1 + 10^{-4}) v_i$ for a strictly positive vector $v \in \mathbb{R}_{>0}^{15}$ on $S_{\mathrm{SCC}}$ at $s_0 = 53/1000$ in 50-digit `mpmath.iv`. Choosing $\delta \in (0, 1)$ small enough that $(1 - \delta)^{s_0} \ge (1 + 10^{-4})^{-1}$ yields $\rho_\delta = \rho(M_{\mathrm{SCC},\delta}(s_0)) \ge 1$ for $M_{\mathrm{SCC},\delta}(s_0)_{ij} = A_{ij} a_{ij}^{s_0}$. Because $A|_{S_{\mathrm{SCC}}}$ is strongly connected (irreducible), Perron–Frobenius gives a strictly positive **left** eigenvector $w^\top M_{\mathrm{SCC},\delta}(s_0) = \rho_\delta w^\top$, defining a consistent symbolic Markov probability measure on finite admissible backward words ending at $i_0$:
   $$\mu_{\mathrm{sym}}([i_k, \dots, i_0]) = \frac{w_{i_k}}{w_{i_0}\, \rho_\delta^k} \prod_{m=1}^{k} a_{i_m, i_{m-1}}^{s_0}.$$
   Fix a vertical slice $\ell = \ell_{u_0} \subset B_{i_0}$. At each finite depth $k$, pick one representative point $p_{i_k,\dots,i_0} \in C(i_k,\dots,i_0) \cap \ell$ (nonempty by Step 1) and define the atomic probability measure
   $$\nu_\ell^{(k)} = \sum_{(i_k,\dots,i_0)} \mu_{\mathrm{sym}}([i_k, \dots, i_0])\, \delta_{p_{i_k,\dots,i_0}}.$$
   By compactness of $\ell$ (Prokhorov / Banach–Alaoglu), extract a weakly convergent subsequence $\nu_\ell^{(k_m)} \Rightarrow \nu_\ell$. Because the depth-$k$ cylinder slices $C(i_k,\dots,i_0) \cap \ell$ are compact, nested, and pairwise disjoint (separated by $\ge c_0 \prod a > 0$), each is both closed and relatively open in their finite union at depth $k$; hence Portmanteau's theorem gives $\nu_\ell(C(i_k,\dots,i_0) \cap \ell) = \mu_{\mathrm{sym}}([i_k, \dots, i_0])$ for every finite admissible word and $\mathrm{supp}(\nu_\ell) \subseteq E_\ell$. For any $r \in (0, c_0 / 2)$, stop each infinite backward itinerary at the unique first index $k \ge 1$ where $\prod_{m=1}^{k} a_{i_m, i_{m-1}} \le 2r / c_0 < \prod_{m=1}^{k-1} a_{i_m, i_{m-1}}$, producing a finite prefix-free stopping partition $\mathcal{W}_r$. Any two distinct stopping words $\omega, \omega' \in \mathcal{W}_r$ share a longest common prefix of length $d < \min(|\omega|, |\omega'|)$ and diverge at $d + 1$, so by the stopping criterion and cylinder separation, $\mathrm{dist}(C(\omega), C(\omega')) \ge c_0 \prod_{m=1}^d a_{i_m, i_{m-1}} > 2r$. Hence any open ball $B_r(p)$ (diameter $2r$) intersects **at most one** stopping cylinder $C(\omega^*) \in \mathcal{W}_r$, yielding the Frostman bound
   $$\nu_\ell(B_r(p)) \le \nu_\ell(C(\omega^*) \cap \ell) \le \frac{w_{\max}}{w_{\min}} \left(\frac{2r}{c_0}\right)^{s_0} = C\, r^{s_0},$$
   and thus $\dim_H(E_\ell) \ge s_0 = 53/1000$ by the Mass Distribution Principle.
5. **Marstrand slicing & flow-box diffeomorphism:** By Marstrand's Slicing Theorem (1954), $\dim_H(\mathcal{S}) \ge 1 + s_0$; since $\Sigma$ is strictly transverse to the Lorenz vector field ($F_z < 0$ on $\mathcal{B}_{\mathrm{SCC}}$), the local flow-box diffeomorphism $(p, t) \mapsto \varphi_t(p)$ yields $\dim_H(\Lambda) \ge 2 + s_0 = 2053/1000$.

### 4. Upper Bound

In 50-digit `mpmath.iv`, `run.py` verifies Leonov's (2002) exact global Lyapunov dimension at the origin:

$$d_L(0) = 3 - \frac{2(\sigma + \beta + 1)}{\sigma + 1 + \sqrt{(\sigma - 1)^2 + 4\sigma\rho}} = 2.40131276358\dots < \frac{2401313}{1000000}.$$

---

## Verification & Fault-Injection Summary

- **Isolated execution:** `PYTHONDONTWRITEBYTECODE=1 python3 -I run.py` prints `{"interval": ["2053/1000", "2401313/1000000"]}` (exit code `0`, `52.55 s` wall time, `141.8 MiB` peak RSS, `58,035` bytes).
- **AFP 400-tuple parity:** Exact `400/400` equality with AFP `Lorenz_Approximation/Result_File_Coarse.html` (release `Isabelle2026`, `2026-10-26`), canonical SHA-256 `1b4eefeccc0416ec44e4d9b460b3a9b88a576820bcade783afc902b6410975ae`.
- **Blind fault-injection (4/4 mutants rejected):**
  1. Tightening `P_L` from `2053` to `2070` (`s_0 = 0.070`) fails the 50-digit `mpmath.iv` Collatz–Wielandt assertion (`AssertionError: Collatz-Wielandt strict check failed at SCC bin 0`).
  2. Shifting Immler's 400 upper trapping-region rectangles in $X_1$ by $+10/256$ fails the adaptive Immler $N_+$-inclusion gate (`AssertionError: 45120 interior slices failed strict |v| < HV or Immler N_+ inclusion`).
  3. Introducing a single-unit gap in `IMMLER_COARSE_RECTS` fails the strip-contiguity gate (`AssertionError: Immler strip gap at index 0`).
  4. Tightening `P_U` from `2401313` to `2401310` fails the 50-digit `mpmath.iv` Leonov upper-bound assertion (`AssertionError: Leonov upper bound check failed`).

---

## References

1. E. N. Lorenz, "Deterministic Nonperiodic Flow," *Journal of the Atmospheric Sciences* **20**(2), 130–141 (1963). DOI: `10.1175/1520-0469(1963)020<0130:DNF>2.0.CO;2`.
2. J. M. Marstrand, "The dimension of Cartesian product sets," *Mathematical Proceedings of the Cambridge Philosophical Society* **50**(2), 198–202 (1954). DOI: `10.1017/S0305004100029236`.
3. G. A. Leonov, "Lyapunov dimension formulas for Hénon and Lorenz attractors," *Algebra i Analiz* **13**(3), 155–170 (2001); English transl. *St. Petersburg Mathematical Journal* **13**(3), 453–464 (2002).
4. W. Tucker, "A Rigorous ODE Solver and Smale's 14th Problem," *Foundations of Computational Mathematics* **2**(1), 53–117 (2002). DOI: `10.1007/s102080010018`.
5. D. Viswanath, "The fractal property of the Lorenz attractor," *Physica D: Nonlinear Phenomena* **190**(1–2), 115–128 (2004). DOI: `10.1016/j.physd.2003.10.006`.
6. F. Immler, "A Verified ODE Solver and the Lorenz Attractor," *Journal of Automated Reasoning* **61**(1–4), 73–111 (2018). DOI: `10.1007/s10817-017-9448-y`; F. Immler & J. Hölzl, *Ordinary Differential Equations*, Archive of Formal Proofs (`https://isa-afp.org/entries/Ordinary_Differential_Equations.html`, ISSN `2150-914x`, BSD License, release `Isabelle2026`, `2026-10-26`, session `Lorenz_Approximation`: `Result_File_Coarse.thy`, `Result_Elements.thy`, `Lorenz_Approximation.thy`).
7. C. G. Moreira, M. J. Pacifico, and S. Romaña, "Hausdorff Dimension, Lagrange and Markov Dynamical Spectra for Geometric Lorenz Attractors," *Bulletin of the American Mathematical Society* **57**(2), 269–292 (2020); arXiv:1611.01174.

---

## AI-Assistance Disclosure

This certified construction, the standalone reproducible computer-assisted verifier `run.py`, and this technical note were developed with the assistance of AI coding and research agents, with every numerical and interval-arithmetic claim independently verified by executing the standalone certificate checker from first principles.
