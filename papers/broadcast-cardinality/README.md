# The Geometry of Auxiliary-Variable Complexity in Broadcast Information Theory: Rank, Common Observables, and Coupled KL Perturbations

**Version:** v1.2 (Final Hard Freeze — IEEE Trans. Inf. Theory Submission Draft)  
**Date:** 2026-12-07  
**Formal Verification:** Lean 4.33.1 (`leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `generalized_cardinality_reduction.lean` (11,149 lines, ~32.6 s, 0 errors, 0 warnings, 0 `sorry`, all 30 main theorems strictly `[propext, Classical.choice, Quot.sound]`)

---

## Abstract

We develop a geometric theory of auxiliary-variable cardinality complexity for Marton-type broadcast-channel optimization functionals over arbitrary finite alphabets $|\mathcal{X}| = m \ge 1$, $|\mathcal{Y}_j| = k_j$ and arbitrary row-stochastic transition matrices (allowing zero transition probabilities). Rather than bounding auxiliary cardinalities by the raw input alphabet size $m$, we show that auxiliary complexity is governed by the linear-algebraic geometry of the receiver transition operators: individual receiver ranks $r_j = \operatorname{rank}(T_j)$, the **common-observable dimension** $d_S = \dim\bigl(\bigcap_{j \in S} E_j\bigr)$ of the dual receiver subspaces on the zero-sum hyperplane $Z_m$, and common-component partitions in the sense of Gács and Körner (1973). Our proof engine replaces second-derivative Fisher-information rigidity with exact finite-displacement Kullback–Leibler (KL) remainders $r(t) = (1+t)\log(1+t) - t \ge 0$ tracked all the way to the first simplex boundary.

Our framework rests on four pillars and two multi-letter tensorization applications:
1. **Exact Cardinality Theory (Theorems 1–3 & 5, Lemma 1, Proposition 1):** For two receivers ($r_Y, r_Z$, combined rank $r = \operatorname{rank}([T_Y \mid T_Z])$), we prove existence of a deterministic global maximizer $X = f(U, V)$ with $|U| \le r_Y$, $|V| \le r_Z$, and $|U| + |V| \le r + 1$ under the non-strict **additive** threshold $c_Y \le \beta_1$, $c_Z \le \beta_2$, $(\beta_1 - c_Y) + (\beta_2 - c_Z) \ge 1$, generalizing Marton's dual functional and closing all boundary/degenerate endpoints ($\gamma_2 \ge 0$, $\lambda \in [0, 1]$) of Theorem 3 of Anantharam, Gohari, and Nair (2019). For general $k$-receiver weighted marginal-entropy functionals $G_k$ ($k \ge 2$), **weighted-average coupling** $\Phi_S(\delta)_j = \widetilde{T}_j\bigl(\delta^{(j)} - \sum_{i \in S} w_i \delta^{(i)}\bigr)$ satisfies the **exact rank identity** $\operatorname{rank}(\Phi_S) = \sum_{j \in S}(r_j - 1) - d_S$, yielding the simultaneous subset bound $1 \le |U_i| \le r_i$ and $\sum_{i \in S}|U_i| \le \sum_{i \in S} r_i - d_S$ for **every** subset $S \subseteq \operatorname{Fin} k$ with $\sum_{i \in S}(\beta_i - c_i) \ge 1$. Both bounds are **exact** on independent product channels—yielding a **quadratic** separation ($2n$ vs. $n^2 + 1$) for two receivers and an **exponential** separation ($2k$ vs. $(k - 1)2^k + 1$) for $k$ binary receivers—and for singleton subsets $|S| = 1$ we prove that $\sum_{i \in S}(\beta_i - c_i) \ge 1$ is strictly necessary for the cardinality bound itself.
2. **Structural Common-Component Decomposition (Theorem 4):** Via an exact entropy chain-rule identity for any input partition $C = f(X)$, we establish both an approximate (noisy) decomposition $0 \le M_k(T) - \max_{c\text{ nonempty}} M_k(T^{(c)}) \le \sup_{p_X} \sum_{i \in S} b_i H(C \mid Y_i)$ (coupled with Fano's inequality) and an exact decomposition $M_k(T) = \max_{c\text{ nonempty}} M_k(T^{(c)})$ whenever $C$ is deterministically recoverable from every $Y_i$ ($i \in S$). On $X = (A, B_1, B_2, B_3) \in \{0,1\}^4$, $Y_i = (A, B_i)$, the successive auxiliary-alphabet bounds collapse $33 \to 17 \to 12 \to 11 \to 6$ ($-81.8\%$, reaching the exact minimum).
3. **Robust Approximate-Rank Cardinality Theory (Theorem 6, Proposition 2):** Via a coupled maximal-coupling proof that cancels the common channel variation between $H(Y_j)$ and $H(U_j, Y_j)$, we prove **sharp** uniform total-variation continuity $|G_{k,T}(q) - G_{k,\widehat T}(q)| \le L_*(T, \widehat T)$ with $L_*(T, \widehat T) := \sum_{j=1}^k \max\{\beta_j, c_j, \beta_j - c_j\}\, F_{d_j}(\varepsilon_j)$ (simplifying to $\sum_{j=1}^k \beta_j F_{d_j}(\varepsilon_j)$ whenever $0 \le c_j \le \beta_j$, $33\text{–}40\%$ tighter than the triangle-inequality bound $\sum_j (|c_j| + \beta_j) F_{d_j}(\varepsilon_j)$ on the worked numerical examples), value continuity $|M_k(T) - M_k(\widehat T)| \le L_*(T, \widehat T)$, a $2L_*(T, \widehat T)$ suboptimality certificate for a cardinality-reduced surrogate optimizer $\widehat q$, and **exact sharpness** of $L_*$ at both the single-letter optimized level and the regularized multi-letter level.
4. **Multi-Letter Tensor-Power Geometry & Non-Additivity Bounds (Theorems 7–9, Corollary 3):** For $n$ independent uses $T^{\otimes n}$, we prove the exact tensor-power subspace intersection identities $r_i^{(n)} = r_i^n$ and $d_S^{(n)} + 1 = (d_S + 1)^n$, yielding $\sum_{i \in S}|U_i^{(n)}| \le \sum_{i \in S} r_i^n - (d_S + 1)^n + 1$, together with a **block-length-independent** sharp multi-letter continuity theorem $|M_k(T^{\otimes n})/n - M_k(\widehat T^{\otimes n})/n| \le L_*(T, \widehat T)$ and regularized continuity $|M_\infty(T) - M_\infty(\widehat T)| \le L_*(T, \widehat T)$. Combining these with exact tensorization of both deterministic broadcast channels (Corollary 3) and **arbitrary noisy product broadcast channels** (Theorem 9) yields the universal non-additivity certificate $0 \le M_\infty(T) - M_k(T) \le 2 \sum_{j=1}^k F_{d_j}(\varepsilon_j)$ near any deterministic or noisy product channel.

All thirty theorems, propositions, and lemmas are machine-checked end-to-end in Lean 4.33.1.

---

## Pillar I — Exact Cardinality Theory

### 1.1 Two-Receiver Functional, Main Theorem, Full AGN Closure, and Exact Optimality
Let $\mathcal{X} = \operatorname{Fin} m$ ($m \ge 1$), $\mathcal{Y} = \operatorname{Fin} k_Y$, and $\mathcal{Z} = \operatorname{Fin} k_Z$ be finite alphabets, and let $T_Y : \mathcal{X} \to \Delta(\mathcal{Y})$, $T_Z : \mathcal{X} \to \Delta(\mathcal{Z})$ be arbitrary row-stochastic transition matrices (zero entries allowed). Write $r_Y := \operatorname{rank}(T_Y)$, $r_Z := \operatorname{rank}(T_Z)$, and $r := \operatorname{rank}([T_Y \mid T_Z])$, so $1 \le r_Y, r_Z \le r \le m$. For any joint PMF $q \in \Delta(\operatorname{Fin} k_U \times \operatorname{Fin} k_V \times \operatorname{Fin} m)$ and shaping vector $a : \operatorname{Fin} m \to \mathbb{R}$, define (with Shannon entropy $H$ in nats):
$$G_{\mathrm{gen}}(q) := c_Y H(Y) + c_Z H(Z) + H(U, V) + \delta_1 H(U) + \delta_2 H(V) - (\beta_1 + \delta_1) H(U, Y) - (\beta_2 + \delta_2) H(V, Z) + \sum_{x \in \mathcal{X}} q_X(x)\, a(x).$$

#### Theorem 1 (Generalized Receiver-Rank and Channel-Rank Cardinality Reduction — `G_gen_cardinality_reduction`)
Let $m \ge 1$, let $T_Y, T_Z$ be arbitrary row-stochastic channels on $\operatorname{Fin} m$, and let $\beta_1, \beta_2 \ge 1$, $\delta_1, \delta_2 \ge 0$, $c_Y \le \beta_1$, $c_Z \le \beta_2$ satisfy the **additive threshold**
$$(\beta_1 - c_Y) + (\beta_2 - c_Z) \ge 1.$$
Then for every $a : \operatorname{Fin} m \to \mathbb{R}$, there exist $k_U', k_V' \in \mathbb{N}$, a deterministic map $f : \operatorname{Fin} k_U' \times \operatorname{Fin} k_V' \to \operatorname{Fin} m$, and a PMF $q'$ such that:
1. $1 \le k_U' \le r_Y$, $1 \le k_V' \le r_Z$, and $k_U' + k_V' \le r + 1 \le m + 1$;
2. $q'(u, v, x) = q'_{U,V}(u, v)\,\mathbf{1}_{x = f(u, v)}$ ($X = f(U, V)$ deterministically);
3. $G_{\mathrm{gen}}(q) \le G_{\mathrm{gen}}(q')$ for every finite $(k_U, k_V)$ and every PMF $q$.

*(Proof note: The strict interior $c_Y < \beta_1, c_Z < \beta_2$ is proved directly by the finite-displacement coupled-KL engine below; the boundary cases $c_Y = \beta_1$ or $c_Z = \beta_2$ follow immediately by compactness along $(c_Y - \varepsilon_n, c_Z - \varepsilon_n)$ via pigeonhole on the finitely many pairs $(k_U', k_V')$ and deterministic maps $f$.)*

- **Corollary 1 (`G_T_cardinality_reduction`):** Setting $c_Y = 1 - \alpha$, $c_Z = \alpha$ ($\alpha \in (0, 1)$), $\beta_1 = \beta_2 = 1$, $\delta_1 = \delta_2 = 0$ yields $|U| \le r_Y$, $|V| \le r_Z$, $|U| + |V| \le r + 1$, and $X = f(U, V)$ for Marton's dual sum-rate functional $G_T$.
- **Corollary 2 (`AGN_2019_theorem3` and `AGN_2019_theorem3_full`):** In the interior regime $\gamma_2 > 0, \lambda \in (0, 1)$, expanding mutual informations in the Anantharam–Gohari–Nair (2019) functional $S(q)$ and absorbing $H(Y \mid X), H(Z \mid X)$ into $a(x)$ yields $S(q) = \gamma_2 G_{\mathrm{gen}}(q)$ with $(1 - c_Y) + (1 - c_Z) = 1 + \delta_0/\gamma_2 \ge 1$. Taking the compactness limit along $\gamma_{2,n} = \gamma_2 + \frac{1}{n+1} > 0$ and $\lambda_n = \frac{\lambda(n+1) + 1/2}{n+2} \in (0, 1)$ (`AGN_2019_theorem3_full`) extends our **sharper receiver-rank bounds** ($|U| \le r_Y$, $|V| \le r_Z$, and $|U| + |V| \le r + 1$) to **all** boundary and degenerate endpoints $\gamma_2 \ge 0$ and $\lambda \in [0, 1]$ (including $\gamma_2 = 0$ and $\lambda \in \{0, 1\}$, which AGN 2019 already addressed for the $|\mathcal{X}| + 1$ bound in Remarks 3 and 5). Handling zero-probability channel transitions without a limiting perturbation argument is an advantage of our finite-displacement proof rather than an extension of AGN's original theorem statement.

#### Finite-Displacement Coupled-KL Proof Engine (Overview)
Using the exact KL-remainder $r(t) := (1 + t)\log(1 + t) - t$ ($0 \le r(t) \le t^2$, convex on $[-1, \infty)$), a one-sided $U$-perturbation $q_\varepsilon^U(u,v,x) = q(u,v,x)(1 + \varepsilon\varphi(u))$ with $\sum_u p_U(u)\varphi(u) = 0$ satisfies the exact finite-displacement identity
$$G_{\mathrm{gen}}(q_\varepsilon^U) = G_{\mathrm{gen}}(q) + \varepsilon\, dG_U(q, \varphi) + (\beta_1 - 1) D_U(\varepsilon) + \beta_2 D_{V,Z}(\varepsilon) + \delta_2\bigl(D_{V,Z}(\varepsilon) - D_V(\varepsilon)\bigr) - c_Y D_Y(\varepsilon) - c_Z D_Z(\varepsilon).$$
1. *Individual receiver-rank reduction:* Whenever $k_U > r_Y$, a nonzero $\varphi \in \ker(T_Y \circ \delta p_X^{(U)})$ gives $D_Y = 0$ and $\sum p_U \varphi = 0$; signing $\varphi$ so $dG_U \ge 0$ and using $D_{V,Z} \ge D_Z$, $D_{V,Z} \ge D_V$, $b_2 > 0$ drives $q_\varepsilon^U$ to a simplex boundary without decreasing $G_{\mathrm{gen}}$, reducing $k_U \le r_Y$ (and symmetrically $k_V \le r_Z$).
2. *Algebraic first-order stationarity:* At any global maximizer, $0 \le r(t) \le t^2$ gives $\varepsilon\, dG_U \le C\varepsilon^2$ for small $|\varepsilon|$, forcing $dG_U = dG_V = 0$ purely algebraically, without derivatives or limits.
3. *Coupled boundary collapse:* At a global maximizer minimizing $k_U + k_V$, if $k_U + k_V > r + 1$ then $L(\varphi, \psi) = (T(\delta p_X^{(U)} - \delta p_X^{(V)}), \sum p_U \varphi)$ has a nonzero kernel element $(\varphi, \psi)$ with both $\varphi, \psi \ne 0$. At $\varepsilon = \min(\varepsilon_1, \varepsilon_2) > 0$, all three KL data-processing inequalities ($D_U \ge D_Y$, $D_{V,Z} \ge D_Z$, $D_{V,Z} \ge D_V$, and symmetric counterparts) yield
   $$b_1 \Delta_U + b_2 \Delta_V \ge (b_1 + b_2 - 1)(b_1 D_Y + b_2 D_Z) \ge 0,$$
   forcing both $q_\varepsilon^U$ and $q_\varepsilon^V$ to remain globally optimal while one drops a support symbol, contradiction. Determinism $X = f(U, V)$ follows from convexity in $q(u, v, \cdot)$ for fixed $q_{U,V}$.

#### Theorem 2 (Exact Optimality on Two-Receiver Product Channels — `two_receiver_rank_bound_sharp`)
For any $n_A, n_B \ge 1$ and $\alpha \in (0, 1)$, on the deterministic product broadcast channel $\mathcal{X} = \operatorname{Fin} n_A \times \operatorname{Fin} n_B$ ($m = n_A n_B$), $Y = A$, $Z = B$, $a \equiv 0$:
1. $r_Y = n_A$, $r_Z = n_B$, and $r = \operatorname{rank}([T_Y \mid T_Z]) = n_A + n_B - 1$;
2. $\sup_q G_T(q) = (1 - \alpha)\log n_A + \alpha \log n_B$, attained at uniform independent $(A, B)$ with $U = A$, $V = B$;
3. **Every** global maximizer satisfies $k_U \ge n_A = r_Y$, $k_V \ge n_B = r_Z$, and $k_U + k_V \ge n_A + n_B = r + 1$.

For $n_A = n_B = n$, this gives a **quadratic separation**: $r + 1 = 2n$ (exact) versus the classical input-alphabet bound $m + 1 = n^2 + 1$.

---

### 1.2 Multi-Receiver Weighted-Average Coupling, Common Observables, and Complete Proofs
For a $k$-receiver broadcast channel $T_j : \operatorname{Fin} m \to \Delta(\operatorname{Fin} k_j)$ ($r_j = \operatorname{rank}(T_j)$), consider
$$G_k(q) := \sum_{j=1}^k c_j H(Y_j) + H(U_1, \dots, U_k) - \sum_{j=1}^k \beta_j H(U_j, Y_j) + \sum_{x \in \mathcal{X}} q_X(x)\, a(x).$$
*(Scope note: For $k \ge 3$, $G_k$ is a weighted marginal-entropy generalization of Marton's dual sum-rate functional rather than a full characterization of the multi-receiver Marton achievable region. Throughout this paper, auxiliary-alphabet bounds measure the size of the discrete auxiliary search space required to attain the global supremum, which is distinct from empirical optimization runtime.)*

On the zero-sum hyperplane $Z_m = \{\delta \in \mathbb{R}^m : \sum_x \delta_x = 0\}$, let $\widetilde{T}_j := T_j|_{Z_m} : Z_m \to \mathbb{R}^{k_j}$, $R_j := \operatorname{range}(\widetilde{T}_j)$, $E_j := \operatorname{range}(\widetilde{T}_j^*) \subseteq Z_m^*$ ($\dim E_j = \dim R_j = r_j - 1$), and $d_S := \dim\bigl(\bigcap_{j \in S} E_j\bigr)$. For positive weights $w_i > 0$ ($\sum_{i \in S} w_i = 1$), define $\Phi_S : Z_m^{|S|} \to \prod_{j \in S} R_j$ by
$$\bigl(\Phi_S(\delta)\bigr)_j := \widetilde{T}_j\!\left(\delta^{(j)} - \sum_{i \in S} w_i \delta^{(i)}\right).$$

#### Lemma 1 (Exact Weighted-Average Coupling Rank Identity — `finrank_weighted_coupling_eq`)
For every nonempty $S \subseteq \operatorname{Fin} k$ and positive weights $w_i > 0$ ($\sum_{i \in S} w_i = 1$),
$$\operatorname{rank}(\Phi_S) = \sum_{j \in S} (r_j - 1) - d_S.$$

*Proof.* By rank–nullity for the dual operator $\Phi_S^* : \bigl(\prod_{j \in S} R_j\bigr)^* \to (Z_m^{|S|})^*$, we have $\operatorname{rank}(\Phi_S) = \operatorname{rank}(\Phi_S^*) = \sum_{j \in S} \dim(R_j^*) - \dim\ker(\Phi_S^*) = \sum_{j \in S}(r_j - 1) - \dim\ker(\Phi_S^*)$. Identify $\bigl(\prod_{j \in S} R_j\bigr)^*$ with $\prod_{j \in S} R_j^*$, and for each $\eta = (\eta_j)_{j \in S} \in \prod_{j \in S} R_j^*$, set $g_j := \widetilde{T}_j^*(\eta_j) \in E_j \subseteq Z_m^*$. Since each $\widetilde{T}_j : Z_m \to R_j$ is surjective, its dual $\widetilde{T}_j^* : R_j^* \to E_j$ is a linear isomorphism, so $\eta \mapsto (g_j)_{j \in S}$ identifies $\prod_{j \in S} R_j^*$ with $\prod_{j \in S} E_j$. For any $\delta = (\delta^{(i)})_{i \in S} \in Z_m^{|S|}$,
$$(\Phi_S^*\eta)(\delta) = \sum_{j \in S} \eta_j\!\left(\widetilde{T}_j\!\left(\delta^{(j)} - \sum_{i \in S} w_i \delta^{(i)}\right)\right) = \sum_{j \in S} g_j(\delta^{(j)}) - \sum_{i \in S} w_i \Bigl(\sum_{j \in S} g_j\Bigr)(\delta^{(i)}) = \sum_{i \in S} \left(g_i - w_i \sum_{j \in S} g_j\right)(\delta^{(i)}).$$
Hence $\eta \in \ker(\Phi_S^*)$ if and only if $g_i = w_i \sum_{j \in S} g_j$ for every $i \in S$.
- *($\supseteq$):* Given any $g \in \bigcap_{j \in S} E_j$, setting $g_i := w_i g \in E_i$ satisfies $\sum_{j \in S} g_j = (\sum_{j \in S} w_j) g = g$, so $g_i = w_i \sum_{j \in S} g_j$ for all $i \in S$. The map $g \mapsto (w_i g)_{i \in S}$ is injective because $\sum_{i \in S} w_i g = g$.
- *($\subseteq$):* Conversely, if $g_i = w_i g$ for all $i \in S$ where $g := \sum_{j \in S} g_j$, then because $w_i > 0$ we have $g = w_i^{-1} g_i \in E_i$ for every $i \in S$, so $g \in \bigcap_{j \in S} E_j$ and $(g_i)_{i \in S} = (w_i g)_{i \in S}$.

Therefore $\ker(\Phi_S^*) \cong \bigcap_{j \in S} E_j$, giving $\dim\ker(\Phi_S^*) = d_S$ and $\operatorname{rank}(\Phi_S) = \sum_{j \in S}(r_j - 1) - d_S$. $\square$

#### Theorem 3 (Simultaneous $k$-Receiver Subset Cardinality Reduction — `G_k_subset_cardinality_reduction`)
If $m \ge 1$, $\beta_j \ge 1$, and $c_j \le \beta_j$ ($\forall j \in \operatorname{Fin} k$), then for every $a : \operatorname{Fin} m \to \mathbb{R}$, $G_k$ attains its global supremum $M_k(T)$ at a deterministic $X = f(U_1, \dots, U_k)$ simultaneously satisfying:
1. $1 \le k_U'(i) \le r_i$ for all $i \in \operatorname{Fin} k$;
2. $\sum_{i \in S} k_U'(i) \le \sum_{i \in S} r_i - d_S$ for **every** subset $S \subseteq \operatorname{Fin} k$ with $\sum_{i \in S}(\beta_i - c_i) \ge 1$.

*(For $k = 2$, $S = \{1, 2\}$, Grassmann's formula gives $d_{\{1,2\}} = r_Y + r_Z - r - 1$, recovering $r_Y + r_Z - d_{\{1,2\}} = r + 1$ identically.)*

*Proof.* First, the standard Carathéodory / support-splitting step on each $U_i$ separately reduces every finite auxiliary tuple to $1 \le |U_i| \le r_i$ (if $|U_i| > r_i$, a nonzero $\varphi_i$ with $\sum_{u_i} p_{U_i}(u_i)\varphi_i(u_i) = 0$ and $\widetilde{T}_i(\delta p_X^{(i)}) = 0$ gives $D_{Y_i} = 0$, while for every $l \ne i$, $D_{U_l, Y_l} \ge D_{Y_l}$ and $\beta_l - c_l \ge 0$ give $\Delta G_k^{(i)} \ge \varepsilon\, dG_i$; signing $\varphi_i$ so $dG_i \ge 0$ collapses one symbol of $U_i$ without decreasing $G_k$). Compactness of the product simplex over $k_U(i) \le r_i$ guarantees existence of a global maximizer $q^*$; among all global maximizers with $1 \le k_U(i) \le r_i$ ($\forall i$), choose $q^*$ minimizing the total auxiliary cardinality $\sum_{i=1}^k k_U(i)$, so every marginal $p_{U_i}(u_i) > 0$.

Now fix any subset $S \subseteq \operatorname{Fin} k$ with $\sum_{i \in S} b_i \ge 1$, where $b_j := \beta_j - c_j \ge 0$. Restrict to the strictly positive active subset $S_+ := \{i \in S : b_i > 0\}$: since $b_i = 0$ on $S \setminus S_+$, we have $\sum_{i \in S_+} b_i = \sum_{i \in S} b_i \ge 1$ (so $S_+ \ne \emptyset$), and since $S_+ \subseteq S$ we have $\bigcap_{j \in S} E_j \subseteq \bigcap_{j \in S_+} E_j$, hence $d_S \le d_{S_+}$. Moreover $k_U(i) \le r_i$ for every $i \in S \setminus S_+$, so it suffices to prove $\sum_{i \in S_+} k_U(i) \le \sum_{i \in S_+} r_i - d_{S_+}$.

Suppose for contradiction that $\sum_{i \in S_+} k_U(i) > \sum_{i \in S_+} r_i - d_{S_+}$. Set $B := \sum_{i \in S_+} b_i \ge 1$ and positive weights $w_i := b_i / B > 0$ ($\sum_{i \in S_+} w_i = 1$). Let $V_{S_+} := \prod_{i \in S_+} \{\varphi_i \in \mathbb{R}^{k_U(i)} : \sum_{u_i} p_{U_i}(u_i)\varphi_i(u_i) = 0\}$, which has dimension $\sum_{i \in S_+}(k_U(i) - 1) > \sum_{i \in S_+}(r_i - 1) - d_{S_+} = \operatorname{rank}(\Phi_{S_+})$ by Lemma 1. Composing $\Phi_{S_+}$ with $\varphi_i \mapsto \delta^{(i)} := \sum_{u_i} \varphi_i(u_i) p_{U_i, X}(u_i, \cdot) \in Z_m$ yields a nonzero tuple $(\varphi_i)_{i \in S_+} \in V_{S_+}$ such that $\widetilde{T}_j(\delta^{(j)}) = \widetilde{T}_j(\bar\delta)$ for every $j \in S_+$, where $\bar\delta := \sum_{i \in S_+} w_i \delta^{(i)} \in Z_m$.

For each $i \in S_+$, form the one-sided perturbation $q_\varepsilon^{(i)}(u, x) := q^*(u, x)(1 + \varepsilon\varphi_i(u_i))$. Since $q^*$ is a global maximizer, algebraic first-order stationarity ($0 \le r(t) \le t^2$) forces $dG_i(q^*, \varphi_i) = 0$ for every $i \in S_+$. Because $\varphi \ne 0$ and every nonzero $\varphi_i$ has a negative entry, the first simplex-boundary step size $\varepsilon^* := \min\{\varepsilon > 0 : \exists i \in S_+, u_i,\; 1 + \varepsilon\varphi_i(u_i) = 0\}$ is finite and strictly positive. At $\varepsilon = \varepsilon^*$, the exact finite-displacement KL identity and KL data-processing inequalities ($D_{U_i}^{(i)} \ge D_{Y_i}^{(i)}$ and $D_{U_l, Y_l}^{(i)} \ge D_{Y_l}^{(i)}$) give
$$G_k(q_{\varepsilon^*}^{(i)}) - G_k(q^*) \ge \sum_{l \in S_+} b_l D_{Y_l}^{(i)} - D_{Y_i}^{(i)}.$$
Because $\widetilde{T}_j(\delta^{(j)}) = \widetilde{T}_j(\bar\delta)$, convexity of $p \mapsto D(p \,\|\, p_{Y_j})$ yields $D_{Y_j}^{(j)} \le \sum_{i \in S_+} w_i D_{Y_j}^{(i)}$ for every $j \in S_+$. Weighting by $w_i = b_i / B > 0$ and summing over $i \in S_+$ gives
$$\sum_{i \in S_+} w_i \bigl(G_k(q_{\varepsilon^*}^{(i)}) - G_k(q^*)\bigr) \ge \Bigl(1 - \frac{1}{B}\Bigr)\sum_{j \in S_+} b_j D_{Y_j}^{(j)} \ge 0.$$
Since $q^*$ is globally optimal and $w_i > 0$, every $q_{\varepsilon^*}^{(i)}$ must attain $M_k(T)$, yet at least one $q_{\varepsilon^*}^{(i)}$ drops a support symbol, contradicting minimality of $\sum_l k_U(l)$. Convexity in $q(u, \cdot)$ for fixed $q_{\mathbf{U}}$ yields a deterministic global maximizer $X = f(U_1, \dots, U_k)$. $\square$

#### Theorem 5 (Universal $k$-Receiver Product-Channel Sharpness — `k_receiver_product_bound_sharp`)
For $k \ge 2$, $n_1, \dots, n_k \ge 1$, $\alpha_i > 0$ ($\sum_{i=1}^k \alpha_i = 1$), $X = (A_1, \dots, A_k) \in \prod_i \operatorname{Fin} n_i$, $Y_i = A_i$, $\beta_i = 1$, $c_i = 1 - \alpha_i$, $a \equiv 0$:
1. $r_i = n_i$ ($\forall i$) and $d_S = 0$ ($\forall |S| \ge 2$);
2. $\sup_q G_k(q) = \sum_{i=1}^k (1 - \alpha_i)\log n_i$, attained at $U_i = A_i$;
3. **Every** global maximizer satisfies $k_U(i) \ge n_i = r_i$ ($\forall i$) and $\sum_{i=1}^k k_U(i) \ge \sum_{i=1}^k n_i$.

For $k$ binary receivers ($n_i = 2$, $m = 2^k$), Theorem 3 gives $\sum_{i=1}^k |U_i| \le 2k$ (proven exact by Theorem 5), yielding an **exponential separation** ($2k$ vs. the multi-receiver input-alphabet coupling bound $(k - 1)2^k + 1$).

#### Proposition 1 (Singleton Necessity of the Additive Threshold — `additive_threshold_necessary_singleton`)
For $k = 2$, $m \ge 2$, $Y_1 = X$ (noiseless, $r_1 = m$), $Y_2 = \mathrm{const}$ ($|\mathcal{Y}_2| = 1$), $\beta_1 = \beta_2 = 1$, $0 < b_1 < 1$, $c_1 = 1 - b_1$, $c_2 = 1$, and $a \equiv 0$, the singleton subset $S = \{1\}$ has $\sum_{i \in S}(\beta_i - c_i) = b_1 < 1$ and $r_1 - d_{\{1\}} = m - (m - 1) = 1$, yet:
1. $M_2(T) \ge (1 - b_1)\log m > 0$ (attained at uniform $U_1 = X, U_2 = 0$);
2. **Every** PMF $q$ with $|U_1| \le 1$ satisfies $G_2(q) = -b_1 H(Y_1) + (H(U_2) - H(U_2, Y_2)) \le 0 < M_2(T)$.

Thus for $|S| = 1$, the additive threshold $\sum_{i \in S}(\beta_i - c_i) \ge 1$ is strictly necessary for the cardinality bound $\sum_{i \in S}|U_i| \le \sum_{i \in S} r_i - d_S$ itself (not merely for the perturbation mechanism). For $|S| \ge 2$, the noiseless counterexample $Y_i = X$ ($i \in S$), $U_i = X$ shows $\Delta G_k^{(i)}(\varepsilon) = -(1 - \sum_{j \in S} b_j) D_X < 0$ whenever $\sum_{j \in S} b_j < 1$, establishing necessity for the coupled-KL perturbation mechanism, while necessity for the multi-receiver cardinality bound itself remains open.

---

## Pillar II — Structural Common-Component Decomposition

In the spirit of Gács–Körner common information (Gács and Körner, 1973), when a function $C = f(X)$ of the channel input is deterministically (or approximately) recoverable by a subset $S$ of receivers carrying total weight $\sum_{i \in S}(\beta_i - c_i) \ge 1$, the global optimization of $G_k$ decomposes across the fibers $\{x \in \operatorname{Fin} m : f(x) = c\}$.

### Theorem 4 (Exact & Approximate Common-Component Decomposition + Fano Robustness)
Let $C = f(X)$ be any finite partition of the input alphabet ($f : \operatorname{Fin} m \to \operatorname{Fin} L$), and for each **nonempty** component $c \in \operatorname{Fin} L$ (i.e., $\{x \in \operatorname{Fin} m : f(x) = c\} \ne \emptyset$), let $T^{(c)}$ denote the channel restricted to $\{x : f(x) = c\}$ and $M_k(T^{(c)})$ its component-restricted supremum.
1. **Exact Chain-Rule Identity (`G_k_chain_rule`):** For arbitrary real weights $(c_j, \beta_j)$ and every PMF $q$,
   $$G_k(q) - \sum_{c=1}^L p_C(c)\, G_k(q \mid C = c) = I(C; \mathbf{U}) - \sum_{j=1}^k (\beta_j - c_j)\, I(C; Y_j) - \sum_{j=1}^k \beta_j\, I(C; U_j \mid Y_j).$$
2. **Approximate / Noisy Decomposition (`G_k_common_component_approx`, `M_common_component_approx`):**
   - *Functional bound ($\beta_j \ge 0$, $c_j \le \beta_j$, $\sum_{i \in S} (\beta_i - c_i) \ge 1$):* For every PMF $q$, $G_k(q) \le \sum_c p_C(c)\, G_k(q \mid C = c) + \sum_{i \in S} (\beta_i - c_i) H(C \mid Y_i)$.
   - *Optimized-value bound ($\beta_j \ge 1$, $c_j \le \beta_j$, $\sum_{i \in S} (\beta_i - c_i) \ge 1$):* Writing $b_i := \beta_i - c_i$,
     $$0 \le M_k(T) - \max_{\substack{c \in \operatorname{Fin} L \\ \{x : f(x) = c\} \ne \emptyset}} M_k(T^{(c)}) \le \sup_{p_X} \sum_{i \in S} b_i\, H(C \mid Y_i).$$
3. **Fano Robustness Corollary (`condEntCY_le_fano`):** For $L \ge 2$ and any decoder $g_i : \mathcal{Y}_i \to \operatorname{Fin} L$ with error probability $e_i = \mathbb{P}(g_i(Y_i) \ne C)$, $H(C \mid Y_i) \le h(e_i) + e_i \log(L - 1)$. For $L = 2$ and $1.0\%$ error ($e_i = 0.01$, $\sum_{i \in S} b_i = 1$), the single-component suboptimality gap is at most $h_2(0.01) \approx 0.08079\text{ bits}$ ($0.05600\text{ nats}$).
4. **Exact Decomposition with Restricted-Channel Cardinality (`G_k_common_component_exact`, `G_k_common_component_exact_card`):** Under $\beta_j \ge 1$, $c_j \le \beta_j$, $\sum_{i \in S}(\beta_i - c_i) \ge 1$, if $C = f(X)$ is deterministically recoverable from every $Y_i$ ($i \in S$), then $H(C \mid Y_i) = 0$ ($\forall i \in S$), $M_k(T) = \max_{c\text{ nonempty}} M_k(T^{(c)})$, and there exists a deterministic global maximizer supported purely on a single nonempty component $\{x : f(x) = c^*\}$ satisfying $1 \le |U_i| \le \operatorname{rank}(T_i^{(c^*)})$ and $\sum_{i \in S'} |U_i| \le \sum_{i \in S'} \operatorname{rank}(T_i^{(c^*)}) - d_{S'}(T^{(c^*)})$ for every subset $S'$ with $\sum_{i \in S'}(\beta_i - c_i) \ge 1$.

### Complete 5-Tier Collapse on $X = (A, B_1, B_2, B_3) \in \{0,1\}^4$, $Y_i = (A, B_i)$
With $\beta_j = 1$, $\alpha_1 = \alpha_2 = \alpha_3 = 1/3$, $r_i = 4$, $r = 8$, $d_{\{1,2,3\}} = 1$, and $C = A$ recoverable from every $Y_i$ (restricting to $A = a^*$ gives $r_i^{(a^*)} = 2$):

| Bound Tier | Formula ($k = 3$) | Auxiliary Sum Bound | Reduction vs. Input Bound |
|---|---|---|---|
| Input-alphabet coupling | $(k - 1)m + 1$ | **$33$** | — |
| Combined channel-rank coupling | $(k - 1)r + 1$ | **$17$** | $-48.5\%$ |
| Sum of individual receiver ranks | $r_1 + r_2 + r_3$ | **$12$** | $-63.6\%$ |
| Weighted-average common-observable bound (Theorem 3) | $r_1 + r_2 + r_3 - d_{\{1,2,3\}}$ | **$11$** | $-66.7\%$ |
| **Exact common-component decomposition (Theorem 4)** | **$r_1^{(a^*)} + r_2^{(a^*)} + r_3^{(a^*)}$** | **$6$** *(exact minimum by Theorem 5)* | **$-81.8\%$** |

---

## Pillar III — Robust Approximate-Rank Cardinality Theory

### Theorem 6 (Sharp Total-Variation Continuity & Surrogate Optimizer Guarantee)
Let $T, \widehat T$ be two $k$-receiver row-stochastic channels on the same alphabets ($\mathcal{X} = \operatorname{Fin} m$, $\mathcal{Y}_j = \operatorname{Fin} d_j$) with worst-case row TV distance $\max_x \mathrm{TV}(T_j(x), \widehat T_j(x)) \le \varepsilon_j$, where $\mathrm{TV}(P, Q) := \frac{1}{2}\sum_y |P(y) - Q(y)|$. Define the entropy continuity modulus
$$F_d(\varepsilon) := \begin{cases} 0 & (d \le 1), \\ h(\varepsilon) + \varepsilon\log(d - 1) & (d \ge 2,\; \varepsilon \le 1 - 1/d), \\ \log d & (d \ge 2,\; \varepsilon > 1 - 1/d), \end{cases}$$
and the **sharp continuity modulus**
$$L_*(T, \widehat T) := \sum_{j=1}^k \max\{\beta_j,\; c_j,\; \beta_j - c_j\}\, F_{d_j}(\varepsilon_j)$$
(compare the tight conditional-entropy continuity bounds of Alhejji and Smith, 2020). Whenever $0 \le c_j \le \beta_j$ ($\forall j$), this simplifies to $L_*(T, \widehat T) = \sum_{j=1}^k \beta_j\, F_{d_j}(\varepsilon_j)$—saving the entire $|c_j|$ factor compared to the naive triangle-inequality modulus $\sum_j (|c_j| + \beta_j) F_{d_j}(\varepsilon_j)$ ($33\text{–}40\%$ tighter on the worked numerical examples below).

1. **Entropy TV-Continuity (`entN_tv_continuity`):** For any PMFs $P, Q \in \Delta(\operatorname{Fin} d)$, if $\mathrm{TV}(P, Q) = 0$ then $P = Q$ and $|H(P) - H(Q)| = 0 \le F_d(\varepsilon)$; when $\mathrm{TV}(P, Q) > 0$, the explicit maximal coupling $J(x, y) = \mathbf{1}_{x=y}\min(P(x), Q(x)) + (P(x) - \min(P(x), Q(x)))(Q(y) - \min(P(y), Q(y)))/\mathrm{TV}(P, Q)$ combined with Fano's inequality (`condEntCY_le_fano` with the identity decoder) proves $|H(P) - H(Q)| \le F_d(\mathrm{TV}(P, Q)) \le F_d(\varepsilon)$.
2. **Sharp Uniform Functional Continuity (`G_k_tv_continuity`, assuming $\beta_j \ge 0$):** For **every** finite $k_U$ and PMF $q$ (independent of auxiliary alphabet sizes),
   $$\bigl|G_{k,T}(q) - G_{k,\widehat T}(q)\bigr| \le L_*(T, \widehat T).$$
   *Proof sketch (5-line coupling cancellation):* For each receiver $j$, form the conditional maximal coupling $(U_j, X, Y_j, \widehat Y_j)$ with $\mathbb{P}(Y_j \ne \widehat Y_j \mid X = x) = \mathrm{TV}(T_j(x), \widehat T_j(x)) \le \varepsilon_j$. Set $A := H(Y_j \mid \widehat Y_j)$, $B := H(\widehat Y_j \mid Y_j)$, $A_u := H(Y_j \mid U_j, \widehat Y_j)$, and $B_u := H(\widehat Y_j \mid U_j, Y_j)$. By Fano's inequality and conditioning reduces entropy, $0 \le A_u \le A \le F_{d_j}(\varepsilon_j)$ and $0 \le B_u \le B \le F_{d_j}(\varepsilon_j)$. Receiver $j$'s contribution to $G_{k,T}(q) - G_{k,\widehat T}(q)$ is $\Delta_j = c_j(A - B) - \beta_j(A_u - B_u)$. Since $\beta_j \ge 0$, $\Delta_j \le c_j A + (\beta_j - c_j) B$ and $-\Delta_j \le (\beta_j - c_j) A + c_j B$; splitting on the signs of $c_j$ and $\beta_j - c_j$ yields $|\Delta_j| \le \max\{\beta_j, c_j, \beta_j - c_j\} F_{d_j}(\varepsilon_j)$.
3. **Sharp Value-Function Continuity (`M_tv_continuity`, assuming $\beta_j \ge 1$ and $c_j \le \beta_j$):** $\bigl|M_k(T) - M_k(\widehat T)\bigr| \le L_*(T, \widehat T)$.
4. **Sharp Surrogate Optimizer Certificate (`surrogate_optimizer_guarantee`, assuming $\beta_j \ge 1$ and $c_j \le \beta_j$):** By Theorems 1, 3, and 4, one can select a **cardinality-reduced** global maximizer $\widehat q$ on a low-rank or block-decomposable surrogate channel $\widehat T$; evaluating any global maximizer $\widehat q$ of $\widehat T$ on the true noisy channel $T$ loses at most
   $$M_k(T) - G_{k,T}(\widehat q) \le 2\, L_*(T, \widehat T).$$

### Proposition 2 (Exact Sharpness of $L_*$ at Optimized and Regularized Levels — `continuity_modulus_sharp`)
For any $k$, output alphabets $d_j \ge 2$, error rates $0 \le \varepsilon_j \le 1 - 1/d_j$, and Marton-type weights $\beta_j = 1, c_j = 1 - b_j$ ($b_j \ge 0, \sum_{j=1}^k b_j = 1$, $a \equiv 0$), let $T$ be the product of $d_j$-ary symmetric channels $W_j(a, y) = (1 - \varepsilon_j)\mathbf{1}_{y=a} + \frac{\varepsilon_j}{d_j - 1}\mathbf{1}_{y \ne a}$ and $\widehat T$ be the corresponding noiseless product channel ($\varepsilon_j = 0$). Then $\mathrm{TV}(T_j(x), \widehat T_j(x)) = \varepsilon_j$ for every $j, x$, and
$$\bigl|M_k(T) - M_k(\widehat T)\bigr| = \bigl|M_\infty(T) - M_\infty(\widehat T)\bigr| = \sum_{j=1}^k F_{d_j}(\varepsilon_j) = L_*(T, \widehat T).$$
Hence $L_*(T, \widehat T)$ is **exact** (cannot be improved by any constant factor) in both Theorem 6 (`M_tv_continuity`) and Theorem 8 (`M_reg_tv_continuity`).

*Concrete $0.10\%$ leakage certificates ($\varepsilon_j = 0.001$):*
- On a $3$-receiver channel with $d_j = 4$ (e.g., $0.10\%$ cross-component leakage on $X = (A, B_1, B_2, B_3)$, $Y_i = (A, B_i)$, $\beta_j = 1$, $c_j = 2/3$), $F_4(0.001) = 0.012993\text{ bits}$, so the $6$-symbol single-component surrogate optimizer selected on $\widehat T$ is certified within $2L_* = 0.07796\text{ bits}$ ($0.05404\text{ nats}$, **$40.0\%$ tighter** than the triangle-inequality bound $0.12993\text{ bits}$) of $M_3(T)$.
- On a $2$-receiver channel with $d_1 = d_2 = 64$ ($\beta_j = 1$, $c_1 = 1 - \alpha, c_2 = \alpha$, $\alpha \in (0, 1)$), $F_{64}(0.001) = 0.017385\text{ bits}$, giving a surrogate certificate of $2L_* = 0.06954\text{ bits}$ ($0.04820\text{ nats}$, **$33.3\%$ tighter** than $0.10431\text{ bits}$) regardless of how large the auxiliary alphabets of $T$ might be.

---

## Pillar IV — Multi-Letter Tensor-Power Geometry

### Theorem 7 (Exact Tensor-Power Rank, Common-Observable Scaling, and Cardinality Reduction)
For $n$ independent uses $T^{\otimes n}$ of a $k$-receiver channel $T$, let $V_j := \operatorname{span}\{x \mapsto T_j(x, y) : y \in \mathcal{Y}_j\} \subseteq \mathbb{R}^m$ be the row-observable subspace (which contains $\mathbf{1}$, so $\dim V_j = r_j$ and $\dim(\bigcap_{j \in S} V_j) = d_S + 1$). Characterizing $V^{\otimes n}$ by the coordinate-slice subspace $\{F : \forall t, x,\; F(\operatorname{update} x\, t\, \cdot) \in V\}$ yields $\bigcap_{j \in S} V_j^{\otimes n} = (\bigcap_{j \in S} V_j)^{\otimes n}$ and $\dim(V^{\otimes n}) = (\dim V)^n$, proving:
1. **Exact Tensor-Power Receiver Rank (`tensor_power_receiverRank`):** $\operatorname{rank}(T_j^{\otimes n}) = r_j^n$;
2. **Exact Tensor-Power Common-Observable Dimension (`tensor_power_commonObsDim`):** For every nonempty $S \subseteq \operatorname{Fin} k$, $d_S(T^{\otimes n}) + 1 = (d_S(T) + 1)^n$;
3. **Tensor-Power Cardinality Reduction (`G_k_tensor_power_cardinality_reduction`, assuming $\beta_j \ge 1, c_j \le \beta_j$):** $G_k$ on $T^{\otimes n}$ attains its global supremum at a deterministic $X^n = f(U_1^{(n)}, \dots, U_k^{(n)})$ satisfying $1 \le |U_i^{(n)}| \le r_i^n$ ($\forall i$) and
   $$\sum_{i \in S} |U_i^{(n)}| \le \sum_{i \in S} r_i^n - (d_S + 1)^n + 1$$
   for every subset $S \subseteq \operatorname{Fin} k$ with $\sum_{i \in S}(\beta_i - c_i) \ge 1$ (specializing for $k = 2$ to $|U^{(n)}| + |V^{(n)}| \le r_Y^n + r_Z^n - (d + 1)^n + 1$).

### Theorem 8 (Sharp Block-Length-Independent Multi-Letter Continuity)
Forming the coordinatewise maximal coupling $J_j^{(n)}(u_j, y_1^n, y_2^n) = \sum_{x^n} p_{U_j, X^n}(u_j, x^n) \prod_{t=1}^n K_j(x_t; y_{1,t}, y_{2,t})$ for each receiver $j$ and applying chain-rule subadditivity of conditional entropy $H(Y_j^n \mid \widehat Y_j^n) \le \sum_{t=1}^n H(Y_{j,t} \mid \widehat Y_{j,t}) \le n\, F_{d_j}(\varepsilon_j)$ (and symmetrically $H(\widehat Y_j^n \mid Y_j^n) \le n\, F_{d_j}(\varepsilon_j)$) together with the 5-line coupling cancellation of Theorem 6 (compare the hybrid-channel telescoping approach of Leung and Smith, 2009) proves:
1. **Sharp Linear-in-$n$ Functional Continuity (`G_k_tensor_power_tv_continuity`, assuming $\beta_j \ge 0$):** $\bigl|G_{k, T^{\otimes n}}(q) - G_{k, \widehat T^{\otimes n}}(q)\bigr| \le n \cdot L_*(T, \widehat T)$;
2. **Sharp Block-Length-Independent Normalized Value Continuity (`M_tensor_power_tv_continuity`, assuming $\beta_j \ge 1, c_j \le \beta_j$):** For all $n \ge 1$,
   $$\left|\frac{M_k(T^{\otimes n})}{n} - \frac{M_k(\widehat T^{\otimes n})}{n}\right| \le L_*(T, \widehat T);$$
3. **Sharp Regularized Multi-Letter Continuity (`M_reg_tv_continuity`, assuming $\beta_j \ge 1, c_j \le \beta_j$):** Defining $M_\infty(T) := \sup_{n \ge 1} \frac{M_k(T^{\otimes n}, a=0)}{n}$,
   $$\bigl|M_\infty(T) - M_\infty(\widehat T)\bigr| \le L_*(T, \widehat T).$$

---

## Applications: Bounding Multi-Letter Non-Additivity Near Deterministic and Noisy Product Channels

Combining Theorems 6 and 8 with exact tensorization of two broad channel families—deterministic broadcast channels and **arbitrary noisy product broadcast channels**—yields direct, sharp quantitative upper bounds on multi-letter non-additivity $M_\infty(T) - M_k(T)$.

### Corollary 3 (Deterministic Tensorization & Near-Deterministic Non-Additivity — `deterministic_tensorizes`, `near_deterministic_nonadditivity_bound`)
Fix Marton-type weights $\beta_j = 1$, $c_j = 1 - b_j$ ($b_j \ge 0$, $\sum_{j=1}^k b_j = 1$) and zero shaping $a \equiv 0$.
1. **Exact Tensorization of Deterministic Channels (`deterministic_tensorizes`):** For any deterministic broadcast channel $\widehat T$ ($Y_j = f_j(X)$), $G_{k,\widehat T}(q) \le H(\mathbf Y) - \sum_j b_j H(Y_j) = \sum_j b_j H(\mathbf Y \mid Y_j)$ (attained at $U_j = Y_j$), and subadditivity $H(\mathbf Y^n \mid Y_j^n) \le \sum_{t=1}^n H(\mathbf Y_t \mid Y_{j,t})$ gives $M_k(\widehat T^{\otimes n}) = n\, M_k(\widehat T)$ ($\forall n \ge 1$), hence $M_\infty(\widehat T) = M_k(\widehat T)$.
2. **Near-Deterministic Non-Additivity Certificate (`near_deterministic_nonadditivity_bound`):** For any row-stochastic channel $T$ within row TV distance $\varepsilon_j$ of $\widehat T$,
   $$0 \le M_\infty(T) - M_k(T) \le 2\, L_*(T, \widehat T) = 2 \sum_{j=1}^k F_{d_j}(\varepsilon_j).$$

*Numerical example (2-receiver ternary channel with $0.10\%$ noise):* For $k = 2$, $d_1 = d_2 = 3$, $\alpha \in (0, 1)$, and $\varepsilon_1 = \varepsilon_2 = 0.001$, $F_3(0.001) = 0.012408\text{ bits}$, certifying $M_\infty(T) - M_2(T) \le 0.04963\text{ bits}$ ($0.03440\text{ nats}$, **$33.3\%$ tighter** than $0.07445\text{ bits}$) across all block lengths $n \ge 1$.

### Theorem 9 (Noisy Product-Channel Tensorization & Near-Product Non-Additivity — `noisy_product_tensorizes`, `near_noisy_product_nonadditivity_bound`)
Let $\mathcal{X} = \prod_{j=1}^k \mathcal{A}_j$ ($|\mathcal{A}_j| = n_j \ge 1$), and let $\widehat T$ be any **noisy product broadcast channel** $\widehat T_j(y_j \mid a_1, \dots, a_k) = W_j(y_j \mid a_j)$ with arbitrary row-stochastic factor channels $W_j : \mathcal{A}_j \to \Delta(\operatorname{Fin} d_j)$. Fix Marton-type weights $\beta_j = 1$, $c_j = 1 - b_j$ ($b_j \ge 0$, $\sum_{j=1}^k b_j = 1$) and zero shaping $a \equiv 0$.
1. **Exact Tensorization of Arbitrary Noisy Product Channels (`noisy_product_tensorizes`):** For every PMF $q$, subadditivity $H(\mathbf U) \le \sum_j H(U_j)$ and entropy concavity across the Markov chain $U_j - A_j - Y_j$ ($H(Y_j \mid U_j) \ge \sum_{a_j} p_{A_j}(a_j) H(W_j(a_j))$) give
   $$G_{k,\widehat T}(q) \le \sum_{j=1}^k \Bigl[(1 - b_j) H(Y_j) - \sum_{a_j} p_{A_j}(a_j)\, H(W_j(a_j))\Bigr],$$
   attained by independent $U_j = A_j$. On $\widehat T^{\otimes n}$, subadditivity $H(Y_j^n) \le \sum_{t=1}^n H(Y_{j,t})$ (since $1 - b_j \ge 0$) and additivity of product-channel row entropies $H(W_j^{\otimes n}(a_j^n)) = \sum_{t=1}^n H(W_j(a_{j,t}))$ yield
   $$M_k(\widehat T^{\otimes n}) = n\, M_k(\widehat T) \quad (\forall n \ge 1), \qquad\text{hence}\qquad M_\infty(\widehat T) = M_k(\widehat T).$$
2. **Near-Noisy-Product Non-Additivity Certificate (`near_noisy_product_nonadditivity_bound`):** For any row-stochastic channel $T$ within row TV distance $\varepsilon_j$ of **any** noisy product channel $\widehat T$,
   $$0 \le M_\infty(T) - M_k(T) \le 2\, L_*(T, \widehat T) = 2 \sum_{j=1}^k F_{d_j}(\varepsilon_j).$$

*Numerical example (2-receiver binary channel with $20\%$ intrinsic noise and $0.10\%$ cross-receiver interference):* Consider a channel $T$ on $\mathcal{X} = \{0,1\}^2 \to \{0,1\}^2$ that differs by $\varepsilon_1 = \varepsilon_2 = 0.001$ in row TV distance from the noisy product channel $\widehat T = \mathrm{BSC}(0.20) \times \mathrm{BSC}(0.20)$. Comparing $T$ against a deterministic channel would incur $\varepsilon = 0.20$ and a vacuous bound $4 F_2(0.20) = 2.888\text{ bits}$. By Theorem 9, comparing $T$ directly against the noisy product channel $\widehat T$ gives $F_2(0.001) = 0.011408\text{ bits}$, certifying
$$0 \le M_\infty(T) - M_2(T) \le 4\, F_2(0.001) = 0.04563\text{ bits} \quad (0.03163\text{ nats})$$
across **all** block lengths $n \ge 1$, despite substantial $20\%$ intrinsic noise per receiver!

---

## Sharpness Status Summary

| Result / Bound | Sharpness Status | Reference / Witness |
|---|---|---|
| Two-receiver bounds $|U| \le r_Y, |V| \le r_Z, |U| + |V| \le r + 1$ (Theorem 1) | **Proved exact** | Theorem 2 (`two_receiver_rank_bound_sharp`): deterministic product channel $X = (A, B)$ |
| $k$-receiver subset bounds $\sum_{i \in S} |U_i| \le \sum_{i \in S} r_i - d_S$ (Theorem 3) | **Proved exact** | Theorem 5 (`k_receiver_product_bound_sharp`): $k$-receiver product channel $X = (A_1, \dots, A_k)$ |
| Weighted-average coupling rank $\operatorname{rank}(\Phi_S) = \sum_{j \in S}(r_j - 1) - d_S$ (Lemma 1) | **Proved exact equality** | Lemma 1 (`finrank_weighted_coupling_eq`) |
| Additive threshold $\sum_{i \in S}(\beta_i - c_i) \ge 1$ | **Proved necessary for $|S| = 1$** (cardinality theorem) & **for all $|S|$** (perturbation mechanism); **open** for $|S| \ge 2$ cardinality theorem | Proposition 1 (`additive_threshold_necessary_singleton`) & noiseless $Y_i = X$ counterexample |
| Continuity modulus $L_*(T, \widehat T)$ in Theorems 6 & 8 (`M_tv_continuity`, `M_reg_tv_continuity`) | **Proved exact** (cannot improve constant $1$) | Proposition 2 (`continuity_modulus_sharp`): $d_j$-ary symmetric vs. noiseless product channel |
| Factor-$2$ in $2L_*(T, \widehat T)$ surrogate & non-additivity bounds (Theorem 6 Part 4, Corollary 3, Theorem 9) | **Unestablished** (triangle inequality over two $L_*$ steps; whether $2$ can be sharpened to $1$ is open) | Follows from $|M_k(T) - M_k(\widehat T)| \le L_*$ + $|M_\infty(T) - M_\infty(\widehat T)| \le L_*$ |

---

## Primary-Source Literature Comparison and Honest Novelty Assessment

| Work | Main Result | Core Proof Mechanism |
|---|---|---|
| **Gács & Körner (1973)**, *Problems of Control and Information Theory* 2(2):149–162 | Common information $C_{\mathrm{GK}}(X; Y)$ via deterministic common components | Characterized extractable common information by connected components of the joint support. |
| **Leung & Smith (2009)**, *Commun. Math. Phys.* 292:201–215 (`arXiv:0810.4931`) | Continuity of regularized quantum channel capacities | Hybrid-channel telescoping across $n$ tensor copies with linear-in-$n$ entropy bounds. |
| **Gohari & Anantharam (2012)**, *IEEE Trans. Inf. Theory* 58(2):608–619 (`arXiv:0904.4541v3`) | $|U| \le |\mathcal{X}|$, $|V| \le |\mathcal{X}|$, $|W| \le |\mathcal{X}| + 4$ for Marton's inner bound | Multiplicative perturbations $p_\varepsilon = p(1 + \varepsilon L)$, second-derivative Fisher-information identity (Lemma 3(2)), and exact single-entropy finite-displacement formula (Lemma 3(3), crediting C. Nair). |
| **Nair (2013)**, *IJAEAM* 5(1):12–20 (`10.1007/s12572-013-0081-7`) | Concave-envelope reformulation of inner/outer bounds | Recasts auxiliary-variable regions as upper concave envelopes of mutual information functionals. |
| **Gohari, Nair, & Anantharam (2013)**, *ISIT* pp. 1272–1276; **Anantharam, Gohari, & Nair (2019)**, *IEEE Trans. Inf. Theory* 65(3):1361–1371 (`10.1109/TIT.2018.2880241`) | $|U| + |V| \le |\mathcal{X}| + 1$, $X = f(U, V)$ for $S(p)$ (Theorem 3 & Proposition 3); $|W| \le |\mathcal{X}| + 4$ (Theorem 4) | Coupled two-sided linear system (Lemma 1); proved Proposition 3 via second derivatives at $\varepsilon = 0$, Appendix Lemma 3 (global linearity of $H(V|Z), H(U|Y)$), and a $\delta_0$ case split. |
| **Alhejji & Smith (2020)**, *ISIT* 2020 (`arXiv:1909.00787`) | Tight uniform continuity bound for equivocation | Optimal TV-continuity bounds for conditional Shannon entropy. |
| **This paper (2026)** | Exact two-receiver ($|U| \le r_Y, |V| \le r_Z, |U| + |V| \le r + 1$, full AGN endpoint closure) & $k$-receiver ($\sum_{i \in S}|U_i| \le \sum_{i \in S} r_i - d_S$, singleton threshold necessity) rank bounds; exact & noisy common-component decomposition; provably sharp coupled TV-continuity $L_*$ & surrogate certificates; tensor-power scaling, block-length-independent regularized continuity, and sharp near-deterministic & near-noisy-product non-additivity bounds | Finite-displacement coupled-KL perturbations + weighted-average coupling + common-component chain rule + slice-subspace tensor-power intersection + coordinatewise maximal coupling with conditional-entropy subadditivity + noisy product tensorization. Eliminates second derivatives, Appendix Lemma 3, and the $\delta_0$ case split, and handles zero transition probabilities directly; verified end-to-end in Lean 4.33.1. |

---

## Reproducibility & Lean 4.33.1 Formalization Summary (30 Verified Theorems)

- **Toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib commit:** `0df444a360eaa60ab8c11dca51a86af692955474`
- **Standalone artifact:** `generalized_cardinality_reduction.lean` (11,149 lines, imports only `Mathlib`, compiles in ~32.6 s with 0 errors, 0 warnings, 0 `sorry`)

| Pillar | Verified Theorem / Lemma | Role |
|---|---|---|
| **I. Exact Cardinality** | `G_gen_cardinality_reduction` | Theorem 1 (2-receiver non-strict additive threshold + receiver/channel ranks + determinism) |
| | `G_T_cardinality_reduction`, `AGN_2019_theorem3`, `AGN_2019_theorem3_full` | Corollaries 1 & 2 (Marton dual functional & AGN 2019 Theorem 3 with full $\gamma_2 \ge 0, \lambda \in [0, 1]$ closure) |
| | `two_receiver_rank_bound_sharp` | Theorem 2 (exact optimality on 2-receiver product channels; quadratic separation) |
| | `finrank_weighted_coupling_eq` | Lemma 1 (exact rank identity $\operatorname{rank}(\Phi_S) = \sum_{j \in S}(r_j - 1) - d_S$) |
| | `G_k_subset_cardinality_reduction` | Theorem 3 (simultaneous $k$-receiver common-observable subset bounds, without requiring $c_i < \beta_i$) |
| | `k_receiver_product_bound_sharp` | Theorem 5 (universal $k$-receiver sharpness; exponential separation $2k$ vs. $(k-1)2^k+1$) |
| | `additive_threshold_necessary_singleton` | Proposition 1 (strict necessity of $\sum_{i \in S}(\beta_i - c_i) \ge 1$ for $|S| = 1$) |
| **II. Decomposition** | `G_k_chain_rule` | Theorem 4 (exact entropy chain-rule identity for any input partition $C = f(X)$) |
| | `G_k_common_component_approx`, `M_common_component_approx` | Theorem 4 (noisy common-component functional & value-function bounds) |
| | `condEntCY_le_fano` | Theorem 4 (Fano's inequality $H(C \mid Y_i) \le h(e_i) + e_i\log(L - 1)$) |
| | `G_k_common_component_exact`, `G_k_common_component_exact_card` | Theorem 4 (exact single-component decomposition + restricted-channel cardinality bounds) |
| **III. Robustness** | `entN_tv_continuity` | Theorem 6 (maximal-coupling + Fano proof of $|H(P) - H(Q)| \le F_d(\mathrm{TV}(P, Q))$) |
| | `G_k_tv_continuity`, `M_tv_continuity`, `surrogate_optimizer_guarantee` | Theorem 6 (sharp $L_*$ functional/value TV-continuity & $2L_*$ surrogate bound) |
| | `continuity_modulus_sharp` | Proposition 2 (exact sharpness of $L_*$ at both $M_k$ and $M_\infty$ levels) |
| **IV. Multi-Letter** | `tensor_power_receiverRank`, `tensor_power_commonObsDim` | Theorem 7 (exact tensor-power scaling $r_i^n$ and $(d_S + 1)^n - 1$) |
| | `G_k_tensor_power_cardinality_reduction` | Theorem 7 (multi-letter cardinality bound $\sum r_i^n - (d_S + 1)^n + 1$) |
| | `G_k_tensor_power_tv_continuity`, `M_tensor_power_tv_continuity`, `M_reg_tv_continuity` | Theorem 8 (sharp $L_*$ linear-in-$n$, normalized, and regularized TV-continuity) |
| **Applications** | `deterministic_tensorizes`, `near_deterministic_nonadditivity_bound` | Corollary 3 (deterministic tensorization & sharp near-deterministic non-additivity bound) |
| | `noisy_product_tensorizes`, `near_noisy_product_nonadditivity_bound` | Theorem 9 (arbitrary noisy product tensorization & sharp near-noisy-product non-additivity bound) |

Kernel `#print axioms` output (all 30 theorems strictly `[propext, Classical.choice, Quot.sound]`):
```text
'CoupledKLCardinality.G_gen_cardinality_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.G_T_cardinality_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.AGN_2019_theorem3' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.AGN_2019_theorem3_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.two_receiver_rank_bound_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.finrank_weighted_coupling_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.G_k_subset_cardinality_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.G_k_chain_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.G_k_common_component_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.condEntCY_le_fano' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.G_k_common_component_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.k_receiver_product_bound_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.M_common_component_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.G_k_common_component_exact_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.entN_tv_continuity' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.G_k_tv_continuity' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.M_tv_continuity' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.surrogate_optimizer_guarantee' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.tensor_power_receiverRank' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.tensor_power_commonObsDim' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.G_k_tensor_power_cardinality_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.G_k_tensor_power_tv_continuity' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.M_tensor_power_tv_continuity' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.M_reg_tv_continuity' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.deterministic_tensorizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.near_deterministic_nonadditivity_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.noisy_product_tensorizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.near_noisy_product_nonadditivity_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.continuity_modulus_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.additive_threshold_necessary_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## References

1. P. Gács and J. Körner, "Common information is far less than mutual information," *Problems of Control and Information Theory*, vol. 2, no. 2, pp. 149–162, 1973.
2. K. Marton, "A coding theorem for the discrete memoryless broadcast channel," *IEEE Transactions on Information Theory*, vol. 25, no. 3, pp. 306–311, May 1979.
3. D. Leung and G. Smith, "Continuity of quantum channel capacities," *Communications in Mathematical Physics*, vol. 292, pp. 201–215, 2009 (`arXiv:0810.4931`, DOI: `10.1007/s00220-009-0833-1`).
4. A. A. Gohari and V. Anantharam, "Evaluation of Marton's inner bound for the general broadcast channel," *IEEE Transactions on Information Theory*, vol. 58, no. 2, pp. 608–619, Feb. 2012 (`arXiv:0904.4541v3`).
5. A. Gohari, C. Nair, and V. Anantharam, "On Marton's inner bound for broadcast channels," in *Proc. IEEE International Symposium on Information Theory (ISIT)*, pp. 586–590, 2012 (`arXiv:1202.0898v1`).
6. C. Nair, "Upper concave envelopes and auxiliary random variables," *International Journal of Advances in Engineering Sciences and Applied Mathematics*, vol. 5, no. 1, pp. 12–20, Mar. 2013 (DOI: `10.1007/s12572-013-0081-7`).
7. A. Gohari, C. Nair, and V. Anantharam, "Improved cardinality bounds on the auxiliary random variables in Marton's inner bound," in *Proc. IEEE International Symposium on Information Theory (ISIT)*, pp. 1272–1276, 2013 (DOI: `10.1109/ISIT.2013.6620431`).
8. V. Anantharam, A. Gohari, and C. Nair, "On the evaluation of Marton's inner bound for two-receiver broadcast channels," *IEEE Transactions on Information Theory*, vol. 65, no. 3, pp. 1361–1371, Mar. 2019 (DOI: `10.1109/TIT.2018.2880241`).
9. M. A. Alhejji and G. Smith, "A tight uniform continuity bound for equivocation," in *Proc. IEEE International Symposium on Information Theory (ISIT)*, 2020 (`arXiv:1909.00787`).
10. A. Gohari, Y. Liu, and C. Nair, "A conjecture regarding the optimizers of Marton's inner bound for the two-receiver broadcast channel," presented at *IEEE International Symposium on Information Theory (ISIT)*, 2025.
11. M. Huang, Y. Liu, and Y. Liu, "Sub-optimality of Marton's inner bound for the two-receiver broadcast channel," `arXiv:2608.19869`, 2026.

---

*AI-Assistance Disclosure:* The mathematical generalizations, primary-source literature verification, standalone exposition, and Lean 4.33.1 formalization in this paper were developed with AI assistance, with all thirty main theorems, propositions, and lemmas mechanically verified end-to-end by the Lean 4.33.1 kernel.
