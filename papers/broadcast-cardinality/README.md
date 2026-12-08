# The Geometry of Auxiliary-Variable Complexity in Broadcast Information Theory: Common-Observable Subspaces, Coupled KL Perturbations, and Marton Sum-Rate Stability

**Version:** v2.0 Preprint  
**Date:** 2026-12-07  
**Formal Verification:** Lean 4.33.1 (`leanprover/lean4:v4.33.1`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), `BroadcastCardinality/GeneralizedCardinalityReduction.lean` (12,754 lines, SHA-256 `a4efbd31a1f76606c2bfb20f11285cdaa79211fa4fb8c4a1fd822cbd04b78cf6`, 0 errors, 0 warnings, 0 `sorry`, all 35 source theorems strictly `[propext, Classical.choice, Quot.sound]`, `lake build BroadcastCardinality` and `lake env leanchecker` clean)

---

## Abstract

We develop a geometric theory of auxiliary-variable cardinality complexity and total-variation stability for Marton-type broadcast-channel optimization functionals over arbitrary finite alphabets $|\mathcal{X}| = m \ge 1$, $|\mathcal{Y}_j| = k_j$ and arbitrary row-stochastic transition matrices (allowing zero transition probabilities directly). Rather than bounding auxiliary cardinalities by the raw input alphabet size $m$, we show that auxiliary complexity is governed by the linear-algebraic geometry of the receiver transition operators: individual receiver ranks $r_j = \mathrm{rank}(T_j)$, the **common-observable dimension** $d_S = \dim\bigl(\bigcap_{j \in S} E_j\bigr)$ of the dual receiver subspaces on the zero-sum hyperplane $Z_m$, and channel-wide common-component partitions in the sense of Gács and Körner (1973). Our proof engine builds on the exact finite-displacement Kullback–Leibler (KL) remainder identity $r(t) = (1+t)\log(1+t) - t \ge 0$ of Gohari and Anantharam (2012, `arXiv:0904.4541`, Lemma 2(3)) tracked all the way to the first simplex boundary, in place of second-derivative Fisher-information rigidity.

The paper is organized around our core discovery—the **Simultaneous Common-Observable Subspace Theorem**—and extends it across four pillars plus Marton inner-bound sum-rate stability:

1. **Core Discovery — Simultaneous Common-Observable Subspace Geometry (Lemma 1, Theorems 1–4, Propositions 1–2):** For general $k$-receiver weighted marginal-entropy functionals $G_k$ ($k \ge 2$) with $\beta_j \ge 1$ and $c_j \le \beta_j$, **weighted-average coupling** $\Phi_S(\delta)_j = \widetilde{T}_j\bigl(\delta^{(j)} - \sum_{i \in S} w_i \delta^{(i)}\bigr)$ satisfies the **exact rank identity** $\mathrm{rank}(\Phi_S) = \sum_{j \in S}(r_j - 1) - d_S$ (Lemma 1). This yields the simultaneous subset cardinality bound $1 \le |U_i| \le r_i$ and $\sum_{i \in S}|U_i| \le \sum_{i \in S} r_i - d_S$ for **every** subset $S \subseteq \mathrm{Fin}\, k$ meeting the non-strict **additive sufficient threshold** $\sum_{i \in S}(\beta_i - c_i) \ge 1$, attained by a deterministic $X = f(U_1, \dots, U_k)$ (Theorem 1). For $k = 2$, Grassmann's formula gives $d_{\{1,2\}} = r_Y + r_Z - r - 1$, recovering $|U| \le r_Y$, $|V| \le r_Z$, and $|U| + |V| \le r + 1$ ($r = \mathrm{rank}([T_Y \mid T_Z])$) under $(\beta_1 - c_Y) + (\beta_2 - c_Z) \ge 1$, and extending sharper receiver-rank bounds to all boundary/degenerate endpoints ($\gamma_2 \ge 0$, $\lambda \in [0, 1]$) of Theorem 3 of Anantharam, Gohari, and Nair (2019) (Theorem 2, Corollaries 1–2). The bounds are **exact** both on independent product channels ($d_S = 0$, Theorems 3–4, giving a quadratic $2n$ vs. $n^2 + 1$ cardinality-bound separation for $k = 2$) and on **strictly positive noisy channels** with $d_S > 0$ and no nonconstant Gács–Körner component (Proposition 1: asymmetric binary symmetric channels with $r_Y = r_Z = 2$, $d_{\{1,2\}} = 1$, where $|U| + |V| = 3$ is strictly required). For singleton subsets $|S| = 1$ (where $r_i - d_{\{i\}} = 1$), the additive threshold is strictly necessary (Proposition 2), while necessity for $|S| \ge 2$ remains open.
2. **Channel-Wide Common-Component Decomposition (Theorem 5):** Via an exact entropy chain-rule identity for any input partition $C = f(X)$, we establish both an approximate (noisy) decomposition $0 \le M_k(T) - \max_{c\text{ nonempty}} M_k(T^{(c)}) \le \sup_{p_X} \sum_{i \in S} b_i H(C \mid Y_i)$ (coupled with Fano's inequality under uniform decoding error) and an exact decomposition $M_k(T) = \max_{c\text{ nonempty}} M_k(T^{(c)})$ whenever $C$ is deterministically recoverable from every $Y_i$ ($i \in S$) across all inputs. On $X = (A, B_1, B_2, B_3) \in \{0,1\}^4$, $Y_i = (A, B_i)$, successive auxiliary-alphabet sum bounds tighten $48 \to 12 \to 11 \to 6$ (reaching the exact minimum).
3. **Robust Approximate-Rank Stability & Exact Factor-2 Surrogate Sharpness (Theorem 6, Propositions 3–4):** Via a coupled maximal-coupling proof that cancels the common channel variation between $H(Y_j)$ and $H(U_j, Y_j)$, we prove uniform total-variation continuity $|G_{k,T}(q) - G_{k,\widehat T}(q)| \le L_*(T, \widehat T)$ with $L_*(T, \widehat T) := \sum_{j=1}^k \max\{\beta_j, c_j, \beta_j - c_j\}\, F_{d_j}(\varepsilon_j)$ (simplifying to $\sum_{j=1}^k \beta_j F_{d_j}(\varepsilon_j)$ when $0 \le c_j \le \beta_j$), value continuity $|M_k(T) - M_k(\widehat T)| \le L_*(T, \widehat T)$, and a $2L_*(T, \widehat T)$ suboptimality certificate for any cardinality-reduced surrogate optimizer $\widehat q$ on a row-stochastic approximate-rank surrogate $\widehat T$. We prove that $L_*$ is **exact** at both single-letter optimized and regularized multi-letter levels (Proposition 3), and we prove that the factor $2$ in the general surrogate optimizer certificate $M_k(T) - G_{k,T}(\widehat q) \le 2 L_*(T, \widehat T)$ is **itself exact** (Proposition 4).
4. **Multi-Letter Tensor-Power Geometry, Non-Additivity, and Marton Inner-Bound Sum-Rate Stability (Theorems 7–10, Corollary 3, Lemma 2):** For $n$ independent channel uses $T^{\otimes n}$, we prove the exact tensor-power subspace intersection identities $r_i^{(n)} = r_i^n$ and $d_S^{(n)} + 1 = (d_S + 1)^n$ (Theorem 7), together with block-length-independent continuity $|M_k(T^{\otimes n})/n - M_k(\widehat T^{\otimes n})/n| \le L_*(T, \widehat T)$ and $|M_\infty(T) - M_\infty(\widehat T)| \le L_*(T, \widehat T)$ (Theorem 8), yielding the dual non-additivity certificate $0 \le M_\infty(T) - M_k(T) \le 2 \sum_{j=1}^k F_{d_j}(\varepsilon_j)$ near any deterministic (Corollary 3) or component-separated (Lemma 2) broadcast channel. Crucially, to bridge directly to the Marton inner-bound sum-rate $S_M(T)$ studied by Huang, Liu, and Liu (2026) (which differs strictly from the zero-shaped dual $M_2(T)$), we prove **Marton inner-bound sum-rate TV-continuity** $|S_M(T) - S_M(\widehat T)| \le F_{d_1}(\varepsilon_1) + F_{d_2}(\varepsilon_2)$ (Theorem 9) and the **Marton inner-bound non-additivity gap bound** $0 \le S_M^{(\infty)}(T) - S_M(T) \le 2\bigl(F_{d_1}(\varepsilon_1) + F_{d_2}(\varepsilon_2)\bigr)$ near any channel whose Marton inner-bound sum-rate tensorizes (Theorem 10).

All 35 source theorems (together with all supporting propositions and lemmas) are machine-checked end-to-end in Lean 4.33.1.

---

## Pillar I — Core Discovery: Simultaneous Common-Observable Subspace Geometry

### 1.1 Setting, Common-Observable Subspace, and Weighted-Average Coupling
Let $\mathcal{X} = \mathrm{Fin}\, m$ ($m \ge 1$) and $\mathcal{Y}_j = \mathrm{Fin}\, k_j$ ($j \in \mathrm{Fin}\, k$, $k \ge 2$) be finite alphabets, and let $T_j : \mathcal{X} \to \Delta(\mathcal{Y}_j)$ be arbitrary row-stochastic transition matrices (zero entries allowed). Write $r_j := \mathrm{rank}(T_j) \in \{1, \dots, m\}$. For any finite auxiliary alphabets $\mathcal{U}_i = \mathrm{Fin}\, k_U(i)$, joint PMF $q \in \Delta\bigl((\prod_{i=1}^k \mathcal{U}_i) \times \mathcal{X}\bigr)$, weights $c_j, \beta_j \in \mathbb{R}$, and input shaping vector $a : \mathrm{Fin}\, m \to \mathbb{R}$, define (with Shannon entropy $H$ in nats):
$$G_k(q) := \sum_{j=1}^k c_j H(Y_j) + H(U_1, \dots, U_k) - \sum_{j=1}^k \beta_j H(U_j, Y_j) + \sum_{x \in \mathcal{X}} q_X(x)\, a(x), \qquad M_k(T) := \sup_{k_U, q} G_k(q).$$

*(Scope note: For $k \ge 3$, $G_k$ is a weighted marginal-entropy generalization of Marton's dual sum-rate functional rather than a full characterization of the multi-receiver Marton achievable region. Throughout this paper, auxiliary-alphabet cardinality bounds measure the size of the discrete auxiliary search space required to attain the global supremum, which is distinct from empirical optimization runtime speedup.)*

On the zero-sum hyperplane $Z_m = \{\delta \in \mathbb{R}^m : \sum_x \delta_x = 0\}$, let $\widetilde{T}_j := T_j|_{Z_m} : Z_m \to \mathbb{R}^{k_j}$, $R_j := \mathrm{range}(\widetilde{T}_j)$, and $E_j := \mathrm{range}(\widetilde{T}_j^*) \subseteq Z_m^*$. Since $T_j$ is row-stochastic, $\dim E_j = \dim R_j = r_j - 1$. For any nonempty receiver subset $S \subseteq \mathrm{Fin}\, k$, define the **common-observable dimension**
$$d_S := \dim\!\left(\bigcap_{j \in S} E_j\right).$$
Geometrically, $E_j$ consists of all zero-sum linear functionals on $\Delta(\mathcal{X})$ that receiver $j$ can observe from its output distribution $p_{Y_j} = p_X T_j$; hence $\bigcap_{j \in S} E_j$ is the subspace of input perturbations simultaneously observable by every receiver in $S$. For positive weights $w_i > 0$ ($\sum_{i \in S} w_i = 1$), define the **weighted-average coupling operator** $\Phi_S : Z_m^{|S|} \to \prod_{j \in S} R_j$ by
$$\bigl(\Phi_S(\delta)\bigr)_j := \widetilde{T}_j\!\left(\delta^{(j)} - \sum_{i \in S} w_i \delta^{(i)}\right).$$

#### Lemma 1 (Exact Weighted-Average Coupling Rank Identity — `finrank_weighted_coupling_eq`)
For every nonempty $S \subseteq \mathrm{Fin}\, k$ and positive weights $w_i > 0$ ($\sum_{i \in S} w_i = 1$),
$$\mathrm{rank}(\Phi_S) = \sum_{j \in S} (r_j - 1) - d_S.$$

*Proof.* By rank–nullity for the dual operator $\Phi_S^* : \bigl(\prod_{j \in S} R_j\bigr)^* \to (Z_m^{|S|})^*$, we have $\mathrm{rank}(\Phi_S) = \mathrm{rank}(\Phi_S^*) = \sum_{j \in S} \dim(R_j^*) - \dim\ker(\Phi_S^*) = \sum_{j \in S}(r_j - 1) - \dim\ker(\Phi_S^*)$. Identify $\bigl(\prod_{j \in S} R_j\bigr)^*$ with $\prod_{j \in S} R_j^*$, and for each $\eta = (\eta_j)_{j \in S} \in \prod_{j \in S} R_j^*$, set $g_j := \widetilde{T}_j^*(\eta_j) \in E_j \subseteq Z_m^*$. Since each $\widetilde{T}_j : Z_m \to R_j$ is surjective, its dual $\widetilde{T}_j^* : R_j^* \to E_j$ is a linear isomorphism, identifying $\prod_{j \in S} R_j^*$ with $\prod_{j \in S} E_j$. For any $\delta = (\delta^{(i)})_{i \in S} \in Z_m^{|S|}$,
$$(\Phi_S^*\eta)(\delta) = \sum_{j \in S} \eta_j\!\left(\widetilde{T}_j\!\left(\delta^{(j)} - \sum_{i \in S} w_i \delta^{(i)}\right)\right) = \sum_{j \in S} g_j(\delta^{(j)}) - \sum_{i \in S} w_i \Bigl(\sum_{j \in S} g_j\Bigr)(\delta^{(i)}) = \sum_{i \in S} \left(g_i - w_i \sum_{j \in S} g_j\right)(\delta^{(i)}).$$
Hence $\eta \in \ker(\Phi_S^*)$ if and only if $g_i = w_i \sum_{j \in S} g_j$ for every $i \in S$.
- *($\supseteq$):* Given any $g \in \bigcap_{j \in S} E_j$, setting $g_i := w_i g \in E_i$ satisfies $\sum_{j \in S} g_j = (\sum_{j \in S} w_j) g = g$, so $g_i = w_i \sum_{j \in S} g_j$ for all $i \in S$. The map $g \mapsto (w_i g)_{i \in S}$ is injective because $\sum_{i \in S} w_i g = g$.
- *($\subseteq$):* Conversely, if $g_i = w_i g$ for all $i \in S$ where $g := \sum_{j \in S} g_j$, then because $w_i > 0$ we have $g = w_i^{-1} g_i \in E_i$ for every $i \in S$, so $g \in \bigcap_{j \in S} E_j$ and $(g_i)_{i \in S} = (w_i g)_{i \in S}$.

Therefore $\ker(\Phi_S^*) \cong \bigcap_{j \in S} E_j$, giving $\dim\ker(\Phi_S^*) = d_S$ and $\mathrm{rank}(\Phi_S) = \sum_{j \in S}(r_j - 1) - d_S$. $\square$

---

### 1.2 The Simultaneous Common-Observable Subspace Theorem

#### Theorem 1 (Simultaneous $k$-Receiver Subset Cardinality Reduction — `G_k_subset_cardinality_reduction`)
If $m \ge 1$, $\beta_j \ge 1$, and $c_j \le \beta_j$ ($\forall j \in \mathrm{Fin}\, k$), then for every $a : \mathrm{Fin}\, m \to \mathbb{R}$, $G_k$ attains its global supremum $M_k(T)$ at a deterministic $X = f(U_1, \dots, U_k)$ simultaneously satisfying:
1. $1 \le k_U'(i) \le r_i$ for all $i \in \mathrm{Fin}\, k$;
2. $\sum_{i \in S} k_U'(i) \le \sum_{i \in S} r_i - d_S$ for **every** subset $S \subseteq \mathrm{Fin}\, k$ satisfying the **additive sufficient threshold** $\sum_{i \in S}(\beta_i - c_i) \ge 1$.

*Proof.* Using the exact KL remainder $r(t) := (1 + t)\log(1 + t) - t$ ($0 \le r(t) \le t^2$, convex on $[-1, \infty)$), any one-sided multiplicative perturbation $q_\varepsilon^{(i)}(u, x) = q(u, x)(1 + \varepsilon \varphi_i(u_i))$ with $\sum_{u_i} p_{U_i}(u_i)\varphi_i(u_i) = 0$ satisfies the exact finite-displacement identity
$$G_k(q_\varepsilon^{(i)}) - G_k(q) = \varepsilon\, dG_i(q, \varphi_i) + (\beta_i - 1) D_{U_i}^{(i)}(\varepsilon) + \sum_{l \ne i} \beta_l D_{U_l, Y_l}^{(i)}(\varepsilon) - \sum_{l=1}^k c_l D_{Y_l}^{(i)}(\varepsilon).$$
First, an individual receiver-rank perturbation and rank–nullity collapse on each $U_i$ separately reduces every finite auxiliary tuple to $1 \le |U_i| \le r_i$: whenever $|U_i| > r_i$, the linear map $\varphi_i \mapsto \bigl(\widetilde{T}_i(\delta p_X^{(i)}), \sum_{u_i} p_{U_i}(u_i)\varphi_i(u_i)\bigr)$ has a nonzero kernel element $\varphi_i$, giving $D_{Y_i}^{(i)} = 0$, while for every $l \ne i$, KL data processing $D_{U_l, Y_l}^{(i)} \ge D_{Y_l}^{(i)}$ and $\beta_l - c_l \ge 0$ give $G_k(q_\varepsilon^{(i)}) - G_k(q) \ge \varepsilon\, dG_i(q, \varphi_i)$. Signing $\varphi_i$ so $dG_i \ge 0$ and stepping to the first simplex boundary collapses one support symbol of $U_i$ without decreasing $G_k$. Compactness of the product simplex over $k_U(i) \le r_i$ guarantees existence of a global maximizer $q^*$; among all global maximizers with $1 \le k_U(i) \le r_i$ ($\forall i$), choose $q^*$ minimizing the total auxiliary cardinality $\sum_{i=1}^k k_U(i)$, so every marginal $p_{U_i}(u_i) > 0$.

Now fix any subset $S \subseteq \mathrm{Fin}\, k$ with $\sum_{i \in S} b_i \ge 1$, where $b_j := \beta_j - c_j \ge 0$. Restrict to the strictly positive active subset $S_+ := \{i \in S : b_i > 0\}$: since $b_i = 0$ on $S \setminus S_+$, we have $\sum_{i \in S_+} b_i = \sum_{i \in S} b_i \ge 1$ (so $S_+ \ne \emptyset$), and since $S_+ \subseteq S$ we have $\bigcap_{j \in S} E_j \subseteq \bigcap_{j \in S_+} E_j$, hence $d_S \le d_{S_+}$. Moreover $k_U(i) \le r_i$ for every $i \in S \setminus S_+$, so it suffices to prove $\sum_{i \in S_+} k_U(i) \le \sum_{i \in S_+} r_i - d_{S_+}$.

Suppose for contradiction that $\sum_{i \in S_+} k_U(i) > \sum_{i \in S_+} r_i - d_{S_+}$. Set $B := \sum_{i \in S_+} b_i \ge 1$ and positive weights $w_i := b_i / B > 0$ ($\sum_{i \in S_+} w_i = 1$). Let $V_{S_+} := \prod_{i \in S_+} \{\varphi_i \in \mathbb{R}^{k_U(i)} : \sum_{u_i} p_{U_i}(u_i)\varphi_i(u_i) = 0\}$, which has dimension $\sum_{i \in S_+}(k_U(i) - 1) > \sum_{i \in S_+}(r_i - 1) - d_{S_+} = \mathrm{rank}(\Phi_{S_+})$ by Lemma 1. Composing $\Phi_{S_+}$ with $\varphi_i \mapsto \delta^{(i)} := \sum_{u_i} \varphi_i(u_i) p_{U_i, X}(u_i, \cdot) \in Z_m$ yields a nonzero tuple $(\varphi_i)_{i \in S_+} \in V_{S_+}$ such that $\widetilde{T}_j(\delta^{(j)}) = \widetilde{T}_j(\bar\delta)$ for every $j \in S_+$, where $\bar\delta := \sum_{i \in S_+} w_i \delta^{(i)} \in Z_m$.

For each $i \in S_+$, form the one-sided perturbation $q_\varepsilon^{(i)}(u, x) := q^*(u, x)(1 + \varepsilon\varphi_i(u_i))$. Since $q^*$ is a global maximizer, algebraic first-order stationarity ($0 \le r(t) \le t^2$ gives $\varepsilon\, dG_i \le C\varepsilon^2$ for small $|\varepsilon|$) forces $dG_i(q^*, \varphi_i) = 0$ purely algebraically, without derivatives or limits. Because $\varphi \ne 0$ and every nonzero $\varphi_i$ has a negative entry, the first simplex-boundary step size $\varepsilon^* := \min\{\varepsilon > 0 : \exists i \in S_+, u_i,\; 1 + \varepsilon\varphi_i(u_i) = 0\}$ is finite and strictly positive. At $\varepsilon = \varepsilon^*$, the exact finite-displacement KL identity and KL data-processing inequalities ($D_{U_i}^{(i)} \ge D_{Y_i}^{(i)}$ and $D_{U_l, Y_l}^{(i)} \ge D_{Y_l}^{(i)}$) give
$$G_k(q_{\varepsilon^*}^{(i)}) - G_k(q^*) \ge \sum_{l \in S_+} b_l D_{Y_l}^{(i)} - D_{Y_i}^{(i)}.$$
Because $\widetilde{T}_j(\delta^{(j)}) = \widetilde{T}_j(\bar\delta)$, convexity of $p \mapsto D(p \,\|\, p_{Y_j})$ yields $D_{Y_j}^{(j)} \le \sum_{i \in S_+} w_i D_{Y_j}^{(i)}$ for every $j \in S_+$. Weighting by $w_i = b_i / B > 0$ and summing over $i \in S_+$ gives
$$\sum_{i \in S_+} w_i \bigl(G_k(q_{\varepsilon^*}^{(i)}) - G_k(q^*)\bigr) \ge \Bigl(1 - \frac{1}{B}\Bigr)\sum_{j \in S_+} b_j D_{Y_j}^{(j)} \ge 0.$$
Since $q^*$ is globally optimal and $w_i > 0$, every $q_{\varepsilon^*}^{(i)}$ must attain $M_k(T)$, yet at least one $q_{\varepsilon^*}^{(i)}$ drops a support symbol, contradicting minimality of $\sum_l k_U(l)$. Convexity in $q(u, \cdot)$ for fixed $q_{\mathbf{U}}$ yields a deterministic global maximizer $X = f(U_1, \dots, U_k)$. $\square$

---

### 1.3 Two-Receiver Specialization, AGN (2019) Endpoint Extension, and Dual-to-Region Transfer
For $k = 2$ with receivers $(T_Y, T_Z)$, ranks $r_Y = \mathrm{rank}(T_Y)$, $r_Z = \mathrm{rank}(T_Z)$, and combined rank $r = \mathrm{rank}([T_Y \mid T_Z])$, Grassmann's formula gives $d_{\{1,2\}} = r_Y + r_Z - r - 1$, so $r_Y + r_Z - d_{\{1,2\}} = r + 1$ identically. Including auxiliary marginal terms $\delta_1 H(U) + \delta_2 H(V)$ ($\delta_1, \delta_2 \ge 0$), consider
$$G_{\mathrm{gen}}(q) := c_Y H(Y) + c_Z H(Z) + H(U, V) + \delta_1 H(U) + \delta_2 H(V) - (\beta_1 + \delta_1) H(U, Y) - (\beta_2 + \delta_2) H(V, Z) + \sum_{x \in \mathcal{X}} q_X(x)\, a(x).$$

#### Theorem 2 (Two-Receiver Generalized Rank Cardinality Reduction — `G_gen_cardinality_reduction`)
Let $m \ge 1$, let $T_Y, T_Z$ be arbitrary row-stochastic channels on $\mathrm{Fin}\, m$, and let $\beta_1, \beta_2 \ge 1$, $\delta_1, \delta_2 \ge 0$, $c_Y \le \beta_1$, $c_Z \le \beta_2$ satisfy the **additive sufficient threshold**
$$(\beta_1 - c_Y) + (\beta_2 - c_Z) \ge 1.$$
Then for every $a : \mathrm{Fin}\, m \to \mathbb{R}$, there exist $k_U', k_V' \in \mathbb{N}$, a deterministic map $f : \mathrm{Fin}\, k_U' \times \mathrm{Fin}\, k_V' \to \mathrm{Fin}\, m$, and a PMF $q'$ attaining $\sup_q G_{\mathrm{gen}}(q)$ such that:
1. $1 \le k_U' \le r_Y$, $1 \le k_V' \le r_Z$, and $k_U' + k_V' \le r + 1 \le m + 1$;
2. $q'(u, v, x) = q'_{U,V}(u, v)\,\mathbf{1}_{x = f(u, v)}$ ($X = f(U, V)$ deterministically).

- **Corollary 1 (`G_T_cardinality_reduction`):** Setting $c_Y = 1 - \alpha$, $c_Z = \alpha$ ($\alpha \in (0, 1)$), $\beta_1 = \beta_2 = 1$, $\delta_1 = \delta_2 = 0$ yields $|U| \le r_Y$, $|V| \le r_Z$, $|U| + |V| \le r + 1$, and $X = f(U, V)$ for Marton's dual sum-rate functional $G_T$.
- **Corollary 2 (`AGN_2019_theorem3` and `AGN_2019_theorem3_full`):** Expanding mutual informations in the Anantharam–Gohari–Nair (2019) functional $S(q)$ and absorbing $H(Y \mid X), H(Z \mid X)$ into $a(x)$ yields $S(q) = \gamma_2 G_{\mathrm{gen}}(q)$ with $(1 - c_Y) + (1 - c_Z) = 1 + \delta_0 / \gamma_2 \ge 1$. Compactness along $\gamma_{2,n} = \gamma_2 + \frac{1}{n+1} > 0$, $\lambda_n = \frac{\lambda(n+1) + 1/2}{n+2} \in (0, 1)$ (`AGN_2019_theorem3_full`) extends our **sharper receiver-rank bounds** ($|U| \le r_Y$, $|V| \le r_Z$, $|U| + |V| \le r + 1$) to **all** boundary and degenerate endpoints $\gamma_2 \ge 0$ and $\lambda \in [0, 1]$ (which AGN 2019 addressed for the $|\mathcal{X}| + 1$ bound in Remarks 3 and 5). Handling zero-probability channel transitions without a limiting perturbation is a direct advantage of our finite-displacement proof.

*Scope note on dual-to-Marton-region transfer:* As in Gohari and Anantharam (2012) and Anantharam, Gohari, and Nair (2019), optimizing a dual functional $G_{\mathrm{gen}}$ or $S(q)$ with input shaping $a(x)$ corresponds to evaluating the upper concave envelope over $p_X$ (Nair, 2013) at a single realization $W = w$ of the common auxiliary $W$ in Marton's inner bound. Consequently, Theorems 1–2 yield cardinality bounds on the **conditional** supports $|\mathcal{U}_w| \le r_Y$, $|\mathcal{V}_w| \le r_Z$, $|\mathcal{U}_w| + |\mathcal{V}_w| \le r + 1$ for each $w \in \mathcal{W}$, rather than a single global support bound independent of $|\mathcal{W}|$, and optimizing with a free shaping vector $a(x)$ is distinct from fixed-input-distribution optimization ($p_X$ constrained).

---

### 1.4 Sharpness: Product Channels ($d_S = 0$), Strictly Positive Noisy Channels ($d_S > 0$), and Threshold Necessity

#### Theorem 3 (Two-Receiver Product-Channel Sharpness — `two_receiver_rank_bound_sharp`)
For any $n_A, n_B \ge 1$ and $\alpha \in (0, 1)$, on the deterministic product broadcast channel $\mathcal{X} = \mathrm{Fin}\, n_A \times \mathrm{Fin}\, n_B$ ($m = n_A n_B$), $Y = A$, $Z = B$, $a \equiv 0$:
1. $r_Y = n_A$, $r_Z = n_B$, and $r = \mathrm{rank}([T_Y \mid T_Z]) = n_A + n_B - 1$;
2. $\sup_q G_T(q) = (1 - \alpha)\log n_A + \alpha \log n_B$, attained at uniform independent $(A, B)$ with $U = A$, $V = B$;
3. **Every** global maximizer satisfies $k_U \ge n_A = r_Y$, $k_V \ge n_B = r_Z$, and $k_U + k_V \ge n_A + n_B = r + 1$.

For $n_A = n_B = n$, this gives a **quadratic cardinality-bound separation**: $r + 1 = 2n$ (exact) versus the input-alphabet bound $m + 1 = n^2 + 1$.

#### Theorem 4 (Universal $k$-Receiver Product-Channel Sharpness — `k_receiver_product_bound_sharp`)
For $k \ge 2$, $n_1, \dots, n_k \ge 1$, $\alpha_i > 0$ ($\sum_{i=1}^k \alpha_i = 1$), $X = (A_1, \dots, A_k) \in \prod_i \mathrm{Fin}\, n_i$, $Y_i = A_i$, $\beta_i = 1$, $c_i = 1 - \alpha_i$, $a \equiv 0$:
1. $r_i = n_i$ ($\forall i$) and $d_S = 0$ ($\forall |S| \ge 2$);
2. $\sup_q G_k(q) = \sum_{i=1}^k (1 - \alpha_i)\log n_i$, attained at $U_i = A_i$;
3. **Every** global maximizer satisfies $k_U(i) \ge n_i = r_i$ ($\forall i$) and $\sum_{i=1}^k k_U(i) \ge \sum_{i=1}^k n_i$.

For $k$ independent binary receivers ($n_i = 2$, $|\mathcal{X}| = 2^k$), the individual receiver-rank bounds $|U_i| \le r_i = 2$ give $\sum_{i=1}^k |U_i| \le 2k$ directly (proved exact by Theorem 4), whereas the input alphabet size grows as $2^k$.

#### Proposition 1 (Sharpness of $d_S > 0$ on Strictly Positive Noisy Channels — `common_obs_noisy_sharp`)
Theorems 3–4 witness exactness when $d_S = 0$. To confirm that the common-observable deduction $-d_S$ in Theorem 1 is genuinely sharp even on **strictly positive noisy channels** (which admit **no** nonconstant channel-wide Gács–Körner common component), let $\mathcal{X} = \mathcal{Y}_1 = \mathcal{Y}_2 = \mathrm{Fin}\, 2$, let $T_1 = \mathrm{BSC}(p_1)$ and $T_2 = \mathrm{BSC}(p_2)$ with $0 < p_1 < p_2 < 1/2$, and fix positive Marton weights $b_1, b_2 > 0$ ($b_1 + b_2 = 1$), $c_j = 1 - b_j$, $\beta_j = 1$, $a \equiv 0$. Then:
1. $T_j(x, y) > 0$ for all $j, x, y$ (strict positivity);
2. $r_1 = r_2 = 2$ and $d_{\{1,2\}} = 1$, so Theorem 1 strictly sharpens the individual-rank sum $r_1 + r_2 = 4$ to $|U| + |V| \le r_1 + r_2 - d_{\{1,2\}} = 3$;
3. $-h(p_1) \le M_2(T)$ (attained at uniform $X$ with $U = X, V = 0$, i.e., $|U| = 2, |V| = 1$, $|U| + |V| = 3$);
4. **Every** PMF $q$ with $|U| + |V| \le 2$ (necessarily $|U| = |V| = 1$) satisfies
   $$G_2(q) = -b_1 H(Y_1) - b_2 H(Y_2) \le -b_1 h(p_1) - b_2 h(p_2) < -h(p_1) \le M_2(T).$$

Hence $|U| + |V| = r_1 + r_2 - d_{\{1,2\}} = 3$ is strictly required on this strictly positive noisy channel.

#### Proposition 2 (Singleton Necessity Check for the Additive Threshold — `additive_threshold_necessary_singleton`)
For $k = 2$, $m \ge 2$, $Y_1 = X$ (noiseless, $r_1 = m$), $Y_2 = \mathrm{const}$ ($|\mathcal{Y}_2| = 1$), $\beta_1 = \beta_2 = 1$, $0 < b_1 < 1$, $c_1 = 1 - b_1$, $c_2 = 1$, and $a \equiv 0$, the singleton subset $S = \{1\}$ has $\sum_{i \in S}(\beta_i - c_i) = b_1 < 1$ and $d_{\{1\}} = r_1 - 1$, so the subset bound reduces to $|U_1| \le r_1 - d_{\{1\}} = 1$, yet:
1. $M_2(T) \ge (1 - b_1)\log m > 0$ (attained at uniform $U_1 = X, U_2 = 0$);
2. **Every** PMF $q$ with $|U_1| \le 1$ satisfies $G_2(q) = -b_1 H(Y_1) + (H(U_2) - H(U_2, Y_2)) \le 0 < M_2(T)$.

Thus we distinguish three regimes for the additive threshold $\sum_{i \in S}(\beta_i - c_i) \ge 1$: (i) **sufficiency** is proved for all $S$ in Theorem 1; (ii) **singleton necessity** ($|S| = 1$, where $r_i - d_{\{i\}} = 1$) is proved by Proposition 2; and (iii) for $|S| \ge 2$, the noiseless test $Y_i = X$ ($i \in S$), $U_i = X$ yields $\Delta G_k^{(i)}(\varepsilon) = -(1 - \sum_{j \in S} b_j) D_X < 0$ whenever $\sum_{j \in S} b_j < 1$ (showing necessity for the coupled-KL perturbation mechanism), while necessity for the multi-receiver cardinality bound itself remains open.

---

## Pillar II — Channel-Wide Common-Component Decomposition

In the spirit of Gács and Körner (1973), consider the **channel-wide connected-component input partition graph** induced by deterministic functions $C = f(X)$ of the channel input recoverable by a receiver subset $S$ across all inputs (this is a structural property of the channel transition matrices $T_i$, distinct from input-distribution-dependent Gács–Körner common information $C_{\mathrm{GK}}(Y_1; Y_2)$ for a fixed $p_X$). When $S$ carries total weight $\sum_{i \in S}(\beta_i - c_i) \ge 1$, the global optimization of $G_k$ decomposes across the fibers $\{x \in \mathrm{Fin}\, m : f(x) = c\}$.

### Theorem 5 (Exact & Approximate Common-Component Decomposition + Fano Robustness)
Let $C = f(X)$ be any finite partition of the input alphabet ($f : \mathrm{Fin}\, m \to \mathrm{Fin}\, L$), and for each **nonempty** component $c \in \mathrm{Fin}\, L$ ($\{x \in \mathrm{Fin}\, m : f(x) = c\} \ne \emptyset$), let $T^{(c)}$ denote the channel restricted to $\{x : f(x) = c\}$ and $M_k(T^{(c)})$ its component-restricted supremum.
1. **Exact Chain-Rule Identity (`G_k_chain_rule`):** For arbitrary real weights $(c_j, \beta_j)$ and every PMF $q$,
   $$G_k(q) - \sum_{c=1}^L p_C(c)\, G_k(q \mid C = c) = I(C; \mathbf{U}) - \sum_{j=1}^k (\beta_j - c_j)\, I(C; Y_j) - \sum_{j=1}^k \beta_j\, I(C; U_j \mid Y_j).$$
2. **Approximate / Noisy Decomposition (`G_k_common_component_approx`, `M_common_component_approx`):**
   - *Functional bound ($\beta_j \ge 0$, $c_j \le \beta_j$, $\sum_{i \in S} (\beta_i - c_i) \ge 1$):* For every PMF $q$, $G_k(q) \le \sum_c p_C(c)\, G_k(q \mid C = c) + \sum_{i \in S} (\beta_i - c_i) H(C \mid Y_i)$.
   - *Optimized-value bound ($\beta_j \ge 1$, $c_j \le \beta_j$, $\sum_{i \in S} (\beta_i - c_i) \ge 1$):* Writing $b_i := \beta_i - c_i$,
     $$0 \le M_k(T) - \max_{\substack{c \in \mathrm{Fin}\, L \\ \{x : f(x) = c\} \ne \emptyset}} M_k(T^{(c)}) \le \sup_{p_X} \sum_{i \in S} b_i\, H(C \mid Y_i).$$
3. **Fano Robustness Corollary (`condEntCY_le_fano`):** For $L \ge 2$ and any decoder $g_i : \mathcal{Y}_i \to \mathrm{Fin}\, L$ with error probability $e_i(p_X) = \mathbb{P}_{p_X}(g_i(Y_i) \ne C)$, $H(C \mid Y_i) \le h(e_i(p_X)) + e_i(p_X)\log(L - 1)$. *Uniformity and saturation scope:* Because Part 2 takes $\sup_{p_X}$ over all admissible input distributions and $e \mapsto h(e) + e\log(L - 1)$ is monotone increasing only on $[0, 1 - 1/L]$, converting the optimized-value gap into a universally valid single numerical Fano bound under a **uniform** error bound $\sup_{p_X} e_i(p_X) \le \bar e_i \in [0, 1]$ (for instance, worst-case input-conditional decoding error $\max_x \mathbb{P}(g_i(Y_i) \ne f(x) \mid X = x) \le \bar e_i$) uses the saturated Fano modulus $F_L(\bar e_i) := h(\min(\bar e_i, 1 - 1/L)) + \min(\bar e_i, 1 - 1/L)\log(L - 1)$, yielding $H(C \mid Y_i) \le F_L(\bar e_i)$ and total gap at most $\sum_{i \in S} b_i F_L(\bar e_i)$. For $L = 2$ and uniform $1.0\%$ error ($\bar e_i = 0.01 < 1/2$, $\sum_{i \in S} b_i = 1$), the single-component suboptimality gap is at most $F_2(0.01) = h_2(0.01) \approx 0.08079\text{ bits}$ ($0.05600\text{ nats}$).
4. **Exact Decomposition with Restricted-Channel Cardinality (`G_k_common_component_exact`, `G_k_common_component_exact_card`):** Under $\beta_j \ge 1$, $c_j \le \beta_j$, $\sum_{i \in S}(\beta_i - c_i) \ge 1$, if $C = f(X)$ is deterministically recoverable from every $Y_i$ ($i \in S$) across all inputs, then $H(C \mid Y_i) = 0$ ($\forall i \in S$), $M_k(T) = \max_{c\text{ nonempty}} M_k(T^{(c)})$, and there exists a deterministic global maximizer supported purely on a single nonempty component $\{x : f(x) = c^*\}$ satisfying $1 \le |U_i| \le \mathrm{rank}(T_i^{(c^*)})$ and $\sum_{i \in S'} |U_i| \le \sum_{i \in S'} \mathrm{rank}(T_i^{(c^*)}) - d_{S'}(T^{(c^*)})$ for every subset $S'$ with $\sum_{i \in S'}(\beta_i - c_i) \ge 1$.

### Successive Bound Collapse on $X = (A, B_1, B_2, B_3) \in \{0,1\}^4$, $Y_i = (A, B_i)$
With $\beta_j = 1$, $\alpha_1 = \alpha_2 = \alpha_3 = 1/3$, $m = 16$, $r_i = 4$, $d_{\{1,2,3\}} = 1$, and $C = A$ recoverable from every $Y_i$ (restricting to $A = a^*$ gives $r_i^{(a^*)} = 2$):

| Bound Tier | Formula ($k = 3$) | Auxiliary Sum Bound | Reduction vs. $k m$ |
|---|---|---:|---:|
| Individual input-alphabet bound | $k m$ | **$48$** | — |
| Sum of individual receiver ranks | $r_1 + r_2 + r_3$ | **$12$** | $-75.0\%$ |
| Weighted-average common-observable bound (Theorem 1) | $r_1 + r_2 + r_3 - d_{\{1,2,3\}}$ | **$11$** | $-77.1\%$ |
| **Exact common-component decomposition (Theorem 5)** | **$r_1^{(a^*)} + r_2^{(a^*)} + r_3^{(a^*)}$** | **$6$** *(exact minimum by Theorem 4)* | **$-87.5\%$** |

---

## Pillar III — Robust Approximate-Rank Stability & Exact Factor-2 Surrogate Sharpness

Exact rank reduction applies directly only when $r_j < m$ or $d_S > 0$; in particular, noisy channels with full-rank transition matrices (such as the ternary base broadcast channel used by Huang, Liu, and Liu, 2026) are not directly shrunk by exact rank. The quantitative bridge is the **stochastic approximate rank**
$$r_\varepsilon(T_j) := \min\bigl\{\mathrm{rank}(\widehat T_j) : \widehat T_j \text{ row-stochastic},\; \max_{x \in \mathcal{X}} \mathrm{TV}(T_j(x), \widehat T_j(x)) \le \varepsilon\bigr\},$$
which requires $\widehat T_j$ to remain inside the **row-stochastic TV ball** (strictly distinct from unconstrained SVD or Frobenius low-rank truncation, which may produce negative entries or non-unit row sums).

### Theorem 6 (Sharp Total-Variation Continuity & Surrogate Optimizer Guarantee)
Let $T, \widehat T$ be two $k$-receiver row-stochastic channels on the same alphabets ($\mathcal{X} = \mathrm{Fin}\, m$, $\mathcal{Y}_j = \mathrm{Fin}\, d_j$) with worst-case row TV distance $\max_x \mathrm{TV}(T_j(x), \widehat T_j(x)) \le \varepsilon_j$, where $\mathrm{TV}(P, Q) := \frac{1}{2}\sum_y |P(y) - Q(y)|$. Define the entropy continuity modulus
$$F_d(\varepsilon) := \begin{cases} 0 & (d \le 1), \\ h(\varepsilon) + \varepsilon\log(d - 1) & (d \ge 2,\; \varepsilon \le 1 - 1/d), \\ \log d & (d \ge 2,\; \varepsilon > 1 - 1/d), \end{cases}$$
and the **sharp continuity modulus**
$$L_*(T, \widehat T) := \sum_{j=1}^k \max\{\beta_j,\; c_j,\; \beta_j - c_j\}\, F_{d_j}(\varepsilon_j)$$
(compare the tight conditional-entropy continuity bounds of Alhejji and Smith, 2020). Whenever $0 \le c_j \le \beta_j$ ($\forall j$), this simplifies to $L_*(T, \widehat T) = \sum_{j=1}^k \beta_j\, F_{d_j}(\varepsilon_j)$—saving the entire $|c_j|$ factor compared to the naive triangle-inequality modulus $\sum_j (|c_j| + \beta_j) F_{d_j}(\varepsilon_j)$ ($33\text{–}40\%$ tighter on the worked numerical examples below).

1. **Entropy TV-Continuity (`entN_tv_continuity`):** For any PMFs $P, Q \in \Delta(\mathrm{Fin}\, d)$, $|H(P) - H(Q)| \le F_d(\mathrm{TV}(P, Q)) \le F_d(\varepsilon)$, proved via the explicit maximal coupling and Fano's inequality (`condEntCY_le_fano` with the identity decoder).
2. **Sharp Uniform Functional Continuity (`G_k_tv_continuity`, assuming $\beta_j \ge 0$):** For **every** finite $k_U$ and PMF $q$ (independent of auxiliary alphabet sizes),
   $$\bigl|G_{k,T}(q) - G_{k,\widehat T}(q)\bigr| \le L_*(T, \widehat T).$$
   *Proof sketch (5-line coupling cancellation):* For each receiver $j$, form the conditional maximal coupling $(U_j, X, Y_j, \widehat Y_j)$ with $\mathbb{P}(Y_j \ne \widehat Y_j \mid X = x) = \mathrm{TV}(T_j(x), \widehat T_j(x)) \le \varepsilon_j$. Set $A := H(Y_j \mid \widehat Y_j)$, $B := H(\widehat Y_j \mid Y_j)$, $A_u := H(Y_j \mid U_j, \widehat Y_j)$, and $B_u := H(\widehat Y_j \mid U_j, Y_j)$. By Fano's inequality and conditioning reduces entropy, $0 \le A_u \le A \le F_{d_j}(\varepsilon_j)$ and $0 \le B_u \le B \le F_{d_j}(\varepsilon_j)$. Receiver $j$'s contribution to $G_{k,T}(q) - G_{k,\widehat T}(q)$ is $\Delta_j = c_j(A - B) - \beta_j(A_u - B_u)$. Since $\beta_j \ge 0$, $\Delta_j \le c_j A + (\beta_j - c_j) B$ and $-\Delta_j \le (\beta_j - c_j) A + c_j B$; splitting on the signs of $c_j$ and $\beta_j - c_j$ yields $|\Delta_j| \le \max\{\beta_j, c_j, \beta_j - c_j\} F_{d_j}(\varepsilon_j)$.
3. **Sharp Value-Function Continuity (`M_tv_continuity`, assuming $\beta_j \ge 1$ and $c_j \le \beta_j$):** $\bigl|M_k(T) - M_k(\widehat T)\bigr| \le L_*(T, \widehat T)$.
4. **Surrogate Optimizer Certificate (`surrogate_optimizer_guarantee`, assuming $\beta_j \ge 1$ and $c_j \le \beta_j$):** Selecting any cardinality-reduced global maximizer $\widehat q$ on a row-stochastic surrogate channel $\widehat T$ (via Theorems 1, 2, and 5) and evaluating $\widehat q$ on the true channel $T$ loses at most
   $$M_k(T) - G_{k,T}(\widehat q) \le 2\, L_*(T, \widehat T).$$

### Proposition 3 (Exact Sharpness of $L_*$ at Optimized and Regularized Levels — `continuity_modulus_sharp`)
For any $k$, output alphabets $d_j \ge 2$, error rates $0 \le \varepsilon_j \le 1 - 1/d_j$, and Marton-type weights $\beta_j = 1, c_j = 1 - b_j$ ($b_j \ge 0, \sum_{j=1}^k b_j = 1$, $a \equiv 0$), let $T$ be the product of $d_j$-ary symmetric channels $W_j(a, y) = (1 - \varepsilon_j)\mathbf{1}_{y=a} + \frac{\varepsilon_j}{d_j - 1}\mathbf{1}_{y \ne a}$ and $\widehat T$ be the corresponding noiseless product channel ($\varepsilon_j = 0$). Then $\mathrm{TV}(T_j(x), \widehat T_j(x)) = \varepsilon_j$ for every $j, x$, and
$$\bigl|M_k(T) - M_k(\widehat T)\bigr| = \bigl|M_\infty(T) - M_\infty(\widehat T)\bigr| = \sum_{j=1}^k F_{d_j}(\varepsilon_j) = L_*(T, \widehat T).$$

### Proposition 4 (Exact Factor-2 Sharpness of the Surrogate Optimizer Certificate — `surrogate_factor_two_sharp`)
In general (with input shaping $a$), the factor $2$ in Theorem 6 Part 4 (`surrogate_optimizer_guarantee`) **cannot be improved**. Fix $0 < \varepsilon \le 1/2$, $k = 2$, binary input $\mathcal{X} = \mathrm{Fin}\, 2$, output alphabets $d_1 = 2, d_2 = 1$ (constant receiver 2), weights $\beta = (1, 1)$, $c = (0, 1)$, shaping $a = (0, h(\varepsilon))$, and channels
$$\widehat T_1 = \begin{pmatrix} 1 & 0 \\ 1 - \varepsilon & \varepsilon \end{pmatrix}, \qquad T_1 = \begin{pmatrix} 1 - \varepsilon & \varepsilon \\ 1 & 0 \end{pmatrix}, \qquad T_2 = \widehat T_2 \equiv 1.$$
Then $\mathrm{TV}(T_1(x), \widehat T_1(x)) = \varepsilon$, $\mathrm{TV}(T_2(x), \widehat T_2(x)) = 0$, $L_*(T, \widehat T) = F_2(\varepsilon) = h(\varepsilon)$, the point mass $\widehat q$ at $X = 0$ is a global maximizer of $G_{2,\widehat T}$ (attaining $M_2(\widehat T) = 0$, tied with $X = 1$), yet on $T$ we have $M_2(T) = h(\varepsilon)$ (attained at $X = 1$) while $G_{2,T}(\widehat q) = -h(\varepsilon)$, yielding
$$M_2(T) - G_{2,T}(\widehat q) = 2 h(\varepsilon) = 2\, L_*(T, \widehat T).$$

*Concrete $0.10\%$ leakage certificates ($\varepsilon_j = 0.001$):*
- On a $3$-receiver channel with $d_j = 4$ (e.g., $0.10\%$ cross-component leakage on $X = (A, B_1, B_2, B_3)$, $Y_i = (A, B_i)$, $\beta_j = 1$, $c_j = 2/3$), $F_4(0.001) = 0.012993\text{ bits}$, so the $6$-symbol single-component surrogate optimizer selected on $\widehat T$ is certified within $2L_* = 0.07796\text{ bits}$ ($0.05404\text{ nats}$, **$40.0\%$ tighter** than the triangle-inequality bound $0.12993\text{ bits}$) of $M_3(T)$.
- On a $2$-receiver channel with $d_1 = d_2 = 64$ ($\beta_j = 1$, $c_1 = 1 - \alpha, c_2 = \alpha$, $\alpha \in (0, 1)$), $F_{64}(0.001) = 0.017385\text{ bits}$, giving a surrogate certificate of $2L_* = 0.06954\text{ bits}$ ($0.04820\text{ nats}$, **$33.3\%$ tighter** than $0.10431\text{ bits}$) regardless of how large the auxiliary alphabets of $T$ might be.

---

## Pillar IV — Multi-Letter Tensor-Power Geometry & Marton Sum-Rate Stability

### 4.1 Exact Tensor-Power Subspace Scaling & Dual Multi-Letter Continuity

#### Theorem 7 (Exact Tensor-Power Rank, Common-Observable Scaling, and Cardinality Reduction)
For $n$ independent uses $T^{\otimes n}$ of a $k$-receiver channel $T$, let $V_j := \mathrm{span}\{x \mapsto T_j(x, y) : y \in \mathcal{Y}_j\} \subseteq \mathbb{R}^m$ be the row-observable subspace (which contains $\mathbf{1}$, so $\dim V_j = r_j$ and $\dim(\bigcap_{j \in S} V_j) = d_S + 1$). Characterizing $V^{\otimes n}$ by the coordinate-slice subspace $\{F : \forall t, x,\; F(\mathrm{update}\, x\, t\, \cdot) \in V\}$ yields $\bigcap_{j \in S} V_j^{\otimes n} = (\bigcap_{j \in S} V_j)^{\otimes n}$ and $\dim(V^{\otimes n}) = (\dim V)^n$, proving:
1. **Exact Tensor-Power Receiver Rank (`tensor_power_receiverRank`):** $\mathrm{rank}(T_j^{\otimes n}) = r_j^n$;
2. **Exact Tensor-Power Common-Observable Dimension (`tensor_power_commonObsDim`):** For every nonempty $S \subseteq \mathrm{Fin}\, k$, $d_S(T^{\otimes n}) + 1 = (d_S(T) + 1)^n$;
3. **Tensor-Power Cardinality Reduction (`G_k_tensor_power_cardinality_reduction`, assuming $\beta_j \ge 1, c_j \le \beta_j$):** $G_k$ on $T^{\otimes n}$ attains its global supremum at a deterministic $X^n = f(U_1^{(n)}, \dots, U_k^{(n)})$ satisfying $1 \le |U_i^{(n)}| \le r_i^n$ ($\forall i$) and
   $$\sum_{i \in S} |U_i^{(n)}| \le \sum_{i \in S} r_i^n - (d_S + 1)^n + 1$$
   for every subset $S \subseteq \mathrm{Fin}\, k$ with $\sum_{i \in S}(\beta_i - c_i) \ge 1$.

#### Theorem 8 (Sharp Block-Length-Independent Dual Multi-Letter Continuity)
Forming the coordinatewise maximal coupling $J_j^{(n)}(u_j, y_1^n, y_2^n) = \sum_{x^n} p_{U_j, X^n}(u_j, x^n) \prod_{t=1}^n K_j(x_t; y_{1,t}, y_{2,t})$ for each receiver $j$ and applying chain-rule subadditivity $H(Y_j^n \mid \widehat Y_j^n) \le \sum_{t=1}^n H(Y_{j,t} \mid \widehat Y_{j,t}) \le n\, F_{d_j}(\varepsilon_j)$ together with the 5-line coupling cancellation of Theorem 6 (compare the hybrid-channel telescoping approach of Leung and Smith, 2009) proves:
1. **Sharp Linear-in-$n$ Functional Continuity (`G_k_tensor_power_tv_continuity`, assuming $\beta_j \ge 0$):** $\bigl|G_{k, T^{\otimes n}}(q) - G_{k, \widehat T^{\otimes n}}(q)\bigr| \le n \cdot L_*(T, \widehat T)$;
2. **Sharp Block-Length-Independent Normalized Value Continuity (`M_tensor_power_tv_continuity`, assuming $\beta_j \ge 1, c_j \le \beta_j$):** For all $n \ge 1$,
   $$\left|\frac{M_k(T^{\otimes n})}{n} - \frac{M_k(\widehat T^{\otimes n})}{n}\right| \le L_*(T, \widehat T);$$
3. **Sharp Regularized Multi-Letter Continuity (`M_reg_tv_continuity`, assuming $\beta_j \ge 1, c_j \le \beta_j$):** Defining $M_\infty(T) := \sup_{n \ge 1} \frac{M_k(T^{\otimes n}, a=0)}{n}$,
   $$\bigl|M_\infty(T) - M_\infty(\widehat T)\bigr| \le L_*(T, \widehat T).$$

### 4.2 Dual Tensorization & Near-Deterministic / Near-Component-Separated Non-Additivity

#### Corollary 3 (Deterministic Tensorization & Near-Deterministic Non-Additivity — `deterministic_tensorizes`, `near_deterministic_nonadditivity_bound`)
Fix Marton-type weights $\beta_j = 1$, $c_j = 1 - b_j$ ($b_j \ge 0$, $\sum_{j=1}^k b_j = 1$) and zero shaping $a \equiv 0$.
1. **Exact Tensorization of Deterministic Channels (`deterministic_tensorizes`):** For any deterministic broadcast channel $\widehat T$ ($Y_j = f_j(X)$, whose capacity region was characterized single-letter by Marton, 1977 and Pinsker, 1978), $G_{k,\widehat T}(q) \le H(\mathbf Y) - \sum_j b_j H(Y_j) = \sum_j b_j H(\mathbf Y \mid Y_j)$ (attained at $U_j = Y_j$), and subadditivity $H(\mathbf Y^n \mid Y_j^n) \le \sum_{t=1}^n H(\mathbf Y_t \mid Y_{j,t})$ gives $M_k(\widehat T^{\otimes n}) = n\, M_k(\widehat T)$ ($\forall n \ge 1$), hence $M_\infty(\widehat T) = M_k(\widehat T)$.
2. **Near-Deterministic Non-Additivity Certificate (`near_deterministic_nonadditivity_bound`):** For any row-stochastic channel $T$ within row TV distance $\varepsilon_j$ of $\widehat T$,
   $$0 \le M_\infty(T) - M_k(T) \le 2\, L_*(T, \widehat T) = 2 \sum_{j=1}^k F_{d_j}(\varepsilon_j).$$

#### Lemma 2 (Component-Separated Channel Tensorization & Near-Component-Separated Non-Additivity — `noisy_product_tensorizes`, `near_noisy_product_nonadditivity_bound`)
Let $\mathcal{X} = \prod_{j=1}^k \mathcal{A}_j$ ($|\mathcal{A}_j| = n_j \ge 1$), and let $\widehat T$ be a **component-separated (parallel point-to-point) broadcast channel** $\widehat T_j(y_j \mid a_1, \dots, a_k) = W_j(y_j \mid a_j)$ with arbitrary row-stochastic factor channels $W_j : \mathcal{A}_j \to \Delta(\mathrm{Fin}\, d_j)$. (Here each receiver $j$ observes only its own dedicated input component $A_j$, strictly distinct from product broadcast channels in the sense of Geng, Gohari, Nair, and Yu, 2014.) Fix Marton-type weights $\beta_j = 1$, $c_j = 1 - b_j$ ($b_j \ge 0$, $\sum_{j=1}^k b_j = 1$) and $a \equiv 0$.
1. **Exact Tensorization (`noisy_product_tensorizes`):** $M_k(\widehat T^{\otimes n}) = n\, M_k(\widehat T)$ ($\forall n \ge 1$), hence $M_\infty(\widehat T) = M_k(\widehat T)$.
2. **Near-Component-Separated Non-Additivity Certificate (`near_noisy_product_nonadditivity_bound`):** For any row-stochastic channel $T$ within row TV distance $\varepsilon_j$ of $\widehat T$,
   $$0 \le M_\infty(T) - M_k(T) \le 2\, L_*(T, \widehat T) = 2 \sum_{j=1}^k F_{d_j}(\varepsilon_j).$$

*Example (2-receiver binary channel with $20\%$ intrinsic noise and $0.10\%$ cross-receiver interference):* Comparing $T$ directly against $\widehat T = \mathrm{BSC}(0.20) \times \mathrm{BSC}(0.20)$ ($\varepsilon_1 = \varepsilon_2 = 0.001$) gives $0 \le M_\infty(T) - M_2(T) \le 4 F_2(0.001) = 0.04563\text{ bits}$ ($0.03163\text{ nats}$) across all $n \ge 1$, whereas comparing against a deterministic channel would incur $\varepsilon = 0.20$ and a vacuous bound $4 F_2(0.20) = 2.888\text{ bits}$.

---

### 4.3 Bridging Directly to the Marton Inner-Bound Sum-Rate (Huang–Liu–Liu, 2026)

**Marton Inner-Bound vs. Zero-Shaped Dual Attribution:** The zero-shaped dual functional $M_2(T)$ (with $a \equiv 0$) is **strictly distinct** from the two-receiver Marton inner-bound sum-rate
$$S_M(T_1, T_2) := \sup_{W, U, V, X} \Bigl[\min\bigl(I(W; Y),\; I(W; Z)\bigr) + I(U; Y \mid W) + I(V; Z \mid W) - I(U; V \mid W)\Bigr]$$
and its multi-letter regularization $S_M^{(\infty)}(T_1, T_2) := \sup_{n \ge 1} \frac{1}{n} S_M(T_1^{\otimes n}, T_2^{\otimes n})$. For example, on the noiseless common-output binary channel $Y = Z = X \in \{0, 1\}$, we have $G_2(q) = H(U, V) - H(U, X) - H(V, X) + H(X) = -I(U; V \mid X) - H(X \mid U, V) \le 0$, so $M_2(T) = M_\infty(T) = 0$, whereas the Marton inner-bound sum-rate is $S_M(T) = 1\text{ bit}$ (attained at $W = X$, $U = V = \mathrm{const}$). Huang, Liu, and Liu (2026) establish the strict sub-optimality ($S_M(T) < S_M^{(\infty)}(T)$) of Marton's inner bound using a ternary base channel exhibiting a fixed-input-distribution multi-letter gain, followed by an alphabet-enlarging construction ($\widetilde{\mathcal{X}} = \{0, 1, 2\} \times [N]$ with $N = 2^{2{,}000{,}000}$, Theorem 5) that removes the input constraint.

To provide a direct quantitative stability and non-additivity certificate for the **Marton inner-bound sum-rate** $S_M$ itself, observe that the Marton sum-rate objective admits the exact branch decomposition
$$\min\bigl(I(W; Y),\, I(W; Z)\bigr) + I(U; Y \mid W) + I(V; Z \mid W) - I(U; V \mid W) = \min\bigl(B_1(T_1, T_2, q),\; B_2(T_1, T_2, q)\bigr),$$
where
$$B_1 = \bigl(H(Y) - H(W, U, Y)\bigr) + \bigl(H(W, Z) - H(W, V, Z)\bigr) + H(W, U, V),$$
$$B_2 = \bigl(H(Z) - H(W, V, Z)\bigr) + \bigl(H(W, Y) - H(W, U, Y)\bigr) + H(W, U, V).$$
In branch $B_1$, the $T_1$-variation is $\bigl(H(Y) - H(\widehat Y)\bigr) - \bigl(H(W, U, Y) - H(W, U, \widehat Y)\bigr)$ (bounded by $F_{d_1}(\varepsilon_1)$ via the 5-line coupling cancellation with $c = \beta = 1$), while the $T_2$-variation is $\bigl(H(W, Z) - H(W, \widehat Z)\bigr) - \bigl(H(W, V, Z) - H(W, V, \widehat Z)\bigr) = -H(Z \mid W, V, \widehat Z) + H(Z \mid W, \widehat Z) + \dots$ (bounded by $F_{d_2}(\varepsilon_2)$ via conditioning reduces entropy); branch $B_2$ is symmetric. This proves:

#### Theorem 9 (Marton Inner-Bound Sum-Rate TV Continuity — `marton_sum_rate_tv_continuity`)
For any two 2-receiver row-stochastic broadcast channels $(T_1, T_2)$ and $(\widehat T_1, \widehat T_2)$ on $\mathcal{X} = \mathrm{Fin}\, m$, $\mathcal{Y}_1 = \mathrm{Fin}\, d_1$, $\mathcal{Y}_2 = \mathrm{Fin}\, d_2$ with $\max_x \mathrm{TV}(T_j(x), \widehat T_j(x)) \le \varepsilon_j$ ($j = 1, 2$),
$$\bigl|S_M(T_1, T_2) - S_M(\widehat T_1, \widehat T_2)\bigr| \le F_{d_1}(\varepsilon_1) + F_{d_2}(\varepsilon_2).$$

#### Theorem 10 (Marton Inner-Bound Sum-Rate Non-Additivity Gap Bound — `marton_sum_rate_nonadditivity_bound`)
For **any** reference channel $(\widehat T_1, \widehat T_2)$ satisfying the tensorization hypothesis $S_M^{(\infty)}(\widehat T_1, \widehat T_2) = S_M(\widehat T_1, \widehat T_2)$,
$$0 \le S_M^{(\infty)}(T_1, T_2) - S_M(T_1, T_2) \le 2\bigl(F_{d_1}(\varepsilon_1) + F_{d_2}(\varepsilon_2)\bigr).$$
*(Proof structure: the exported Lean theorem proves the $n$-letter continuity $\bigl|S_M(T_1^{\otimes n}, T_2^{\otimes n})/n - S_M(\widehat T_1^{\otimes n}, \widehat T_2^{\otimes n})/n\bigr| \le F_{d_1}(\varepsilon_1) + F_{d_2}(\varepsilon_2)$ and regularized continuity $\bigl|S_M^{(\infty)}(T_1, T_2) - S_M^{(\infty)}(\widehat T_1, \widehat T_2)\bigr| \le F_{d_1}(\varepsilon_1) + F_{d_2}(\varepsilon_2)$ as internal steps inside `marton_sum_rate_nonadditivity_bound`, then combines them with $S_M^{(\infty)}(\widehat T) = S_M(\widehat T)$. Classical families known in the literature to satisfy tensorization of $S_M$ include deterministic and degraded broadcast channels; the Lean theorem takes `htensor` as an explicit hypothesis.)*

---

## Sharpness Status Summary

### Cardinality, Rank, and Threshold Sharpness

| Result / Bound | Sharpness Status | Reference / Witness |
|---|---|---|
| Weighted-average coupling rank $\mathrm{rank}(\Phi_S) = \sum_{j \in S}(r_j - 1) - d_S$ (Lemma 1) | **Proved exact equality** | `finrank_weighted_coupling_eq` |
| Two-receiver bounds $|U| \le r_Y, |V| \le r_Z, |U| + |V| \le r + 1$ (Theorem 2) | **Proved exact** ($d_S = 0$ and $d_S > 0$) | `two_receiver_rank_bound_sharp` & `common_obs_noisy_sharp` |
| $k$-receiver subset bounds $\sum_{i \in S} |U_i| \le \sum_{i \in S} r_i - d_S$ (Theorem 1) | **Proved exact** ($d_S = 0$ and noisy $d_S = 1$) | `k_receiver_product_bound_sharp` & `common_obs_noisy_sharp` |
| Additive threshold $\sum_{i \in S}(\beta_i - c_i) \ge 1$ | **Sufficient** (Theorem 1); **necessary for $|S| = 1$** ($r_i - d_{\{i\}} = 1$) & **necessary for perturbation mechanism**; **open** for $|S| \ge 2$ cardinality theorem | `additive_threshold_necessary_singleton` & noiseless $Y_i = X$ test |

### Continuity, Surrogate, and Non-Additivity Sharpness (5-Row Audit)

| Stability / Certificate Bound | Sharpness Status | Reference / Witness |
|---|---|---|
| 1. Single-letter functional continuity $\|G_{k,T}(q) - G_{k,\widehat T}(q)\| \le L_*$ | **Proved exact in Marton regime** ($\beta_j = 1, c_j = 1 - b_j$); general arbitrary $(c_j, \beta_j)$ unestablished | `continuity_modulus_sharp` (attained at the maximizing PMF $q$) |
| 2. Single-letter optimized value continuity $\|M_k(T) - M_k(\widehat T)\| \le L_*$ | **Proved exact** (cannot improve constant $1$) | Proposition 3 (`continuity_modulus_sharp`): $d_j$-ary symmetric vs. noiseless product |
| 3. Regularized multi-letter continuity $\|M_\infty(T) - M_\infty(\widehat T)\| \le L_*$ | **Proved exact** (cannot improve constant $1$) | Proposition 3 (`continuity_modulus_sharp`) |
| 4. General surrogate optimizer certificate $M_k(T) - G_{k,T}(\widehat q) \le 2L_*(T, \widehat T)$ | **Proved exact** (factor $2$ cannot be improved!) | Proposition 4 (`surrogate_factor_two_sharp`): binary channel with shaping $a = (0, h(\varepsilon))$ |
| 5. Regularized non-additivity gaps $M_\infty(T) - M_k(T) \le 2L_*$ and $S_M^{(\infty)}(T) - S_M(T) \le 2(F_{d_1}(\varepsilon_1) + F_{d_2}(\varepsilon_2))$ | **Open** whether factor $2$ can be sharpened to $1$ | Triangle inequality across single-letter and regularized continuity |

---

## Primary-Source Literature Comparison

| Work | Main Result | Core Proof Mechanism |
|---|---|---|
| **Gács & Körner (1973)**, *Problems of Control and Information Theory* 2(2):149–162 | Common information $C_{\mathrm{GK}}(X; Y)$ via deterministic common components | Characterized extractable common information by connected components of the joint support. |
| **Marton (1977)**, *Trans. 1977 ISIT*, pp. 243–248; **Pinsker (1978)**, *Problemy Peredachi Informatsii* 14(2):28–34 | Single-letter capacity region of deterministic (noiseless) broadcast channels | Exact single-letter characterization implying tensorization for deterministic broadcast channels. |
| **Marton (1979)**, *IEEE Trans. Inf. Theory* 25(3):306–311 | General two-receiver broadcast channel inner bound | Random binning / covering lemma with auxiliaries $(W, U, V)$. |
| **Leung & Smith (2009)**, *Commun. Math. Phys.* 292:201–215 (`arXiv:0810.4931`) | Continuity of regularized quantum channel capacities | Hybrid-channel telescoping across $n$ tensor copies with linear-in-$n$ entropy bounds. |
| **Gohari & Anantharam (2012)**, *IEEE Trans. Inf. Theory* 58(2):608–619 (`arXiv:0904.4541v3`) | $|U| \le |\mathcal{X}|$, $|V| \le |\mathcal{X}|$, $|W| \le |\mathcal{X}| + 4$ for Marton's inner bound | Multiplicative perturbations $p_\varepsilon = p(1 + \varepsilon L)$, second-derivative Fisher-information identity (Lemma 3(2)), and exact single-entropy finite-displacement formula (Lemma 3(3), crediting C. Nair). |
| **Nair (2013)**, *IJAEAM* 5(1):12–20 (`10.1007/s12572-013-0081-7`) | Concave-envelope reformulation of inner/outer bounds | Recasts auxiliary-variable regions as upper concave envelopes of mutual information functionals. |
| **Anantharam, Gohari, & Nair (2013)**, *ISIT* pp. 1272–1276; **Anantharam, Gohari, & Nair (2019)**, *IEEE Trans. Inf. Theory* 65(3):1361–1371 (`10.1109/TIT.2018.2880241`) | $|U| + |V| \le |\mathcal{X}| + 1$, $X = f(U, V)$ for $S(p)$ (Theorem 3 & Proposition 3); $|W| \le |\mathcal{X}| + 4$ (Theorem 4) | Coupled two-sided linear system (Lemma 1); proved Proposition 3 via second derivatives at $\varepsilon = 0$, Appendix Lemma 3 (global linearity of $H(V|Z), H(U|Y)$), and a $\delta_0$ case split. |
| **Geng, Gohari, Nair, & Yu (2014)**, *IEEE Trans. Inf. Theory* 60(1):22–41 (`arXiv:1105.5438`) | Optimality of Marton's inner bound for classes of product broadcast channels | Novel outer bound matching Marton's inner bound on reversely semi-deterministic and reversely more-capable products. |
| **Gohari, El Gamal, & Anantharam (2014)**, *IEEE Trans. Inf. Theory* 60(7):3748–3762 | Structural properties and evaluation of Marton's inner bound | Perturbation analysis and outer-bound comparisons for Marton's region. |
| **Alhejji & Smith (2020)**, *ISIT* 2020 (`arXiv:1909.00787`) | Tight uniform continuity bound for equivocation | Optimal TV-continuity bounds for conditional Shannon entropy. |
| **Huang, Liu, & Liu (2026)**, `arXiv:2608.19869` | Sub-optimality ($S_M < S_M^{(\infty)}$) of Marton's inner bound for two-receiver broadcast channels | Ternary base channel with a fixed-input-distribution multi-letter gain, followed by an alphabet-enlarging construction ($\widetilde{\mathcal{X}} = \{0,1,2\} \times [N]$, Theorem 5) establishing the unconstrained operational counterexample. |
| **This paper (2026)** | Simultaneous $k$-receiver common-observable bounds ($\sum_{i \in S}|U_i| \le \sum_{i \in S} r_i - d_S$), noisy $d_S = 1$ tightness, AGN endpoint rank-bound extension; exact & noisy common-component decomposition; sharp TV-continuity $L_*$ & exact factor-2 surrogate sharpness; tensor-power scaling, dual & **Marton sum-rate** TV-continuity and non-additivity bounds | Finite-displacement coupled-KL perturbations (building on Gohari & Anantharam 2012) + weighted-average coupling + common-component chain rule + slice-subspace tensor-power intersection + coordinatewise maximal coupling + two-branch Marton decomposition; 20 numbered results (35 Lean 4.33.1 declarations) machine-checked end-to-end. |

---

## Reproducibility & Theorem-to-Lean-Line Index (35 Verified Theorems)

- **Toolchain:** `leanprover/lean4:v4.33.1`
- **Mathlib commit:** `0df444a360eaa60ab8c11dca51a86af692955474`
- **Standalone artifact:** `BroadcastCardinality/GeneralizedCardinalityReduction.lean` (12,754 lines, imports only `Mathlib`, 0 errors, 0 warnings, 0 `sorry`, `lake build BroadcastCardinality` and `lake env leanchecker BroadcastCardinality BroadcastCardinality.GeneralizedCardinalityReduction` clean)

| Paper Result | Lean 4 Theorem / Lemma | Line | Role |
|---|---|---:|---|
| **Lemma 1** | `finrank_weighted_coupling_eq` | 3203 | Exact rank identity $\mathrm{rank}(\Phi_S) = \sum_{j \in S}(r_j - 1) - d_S$ |
| **Theorem 1** | `G_k_subset_cardinality_reduction` | 4814 | Simultaneous $k$-receiver common-observable subset bounds |
| **Theorem 2** | `G_gen_cardinality_reduction_strict` | 1800 | Two-receiver strict-interior additive-threshold reduction |
| **Theorem 2** | `G_gen_cardinality_reduction` | 2377 | Two-receiver non-strict additive-threshold reduction |
| **Corollary 1** | `G_T_cardinality_reduction` | 2434 | Marton dual sum-rate functional receiver/channel-rank bounds |
| **Corollary 2** | `AGN_2019_theorem3` | 2467 | AGN (2019) Theorem 3 interior receiver-rank strengthening |
| **Corollary 2** | `AGN_2019_theorem3_full` | 2559 | AGN endpoint rank-bound extension ($\gamma_2 \ge 0, \lambda \in [0, 1]$) |
| **Theorem 3** | `two_receiver_rank_bound_sharp` | 2837 | Two-receiver product-channel sharpness ($2n$ vs. $n^2 + 1$) |
| **Theorem 4** | `k_receiver_product_bound_sharp` | 6232 | Universal $k$-receiver product-channel sharpness |
| **Proposition 1** | `common_obs_noisy_sharp` | 11392 | Sharpness of $d_S = 1 > 0$ on strictly positive noisy BSCs |
| **Proposition 2** | `additive_threshold_necessary_singleton` | 10877 | Singleton necessity check for $\sum_{i \in S}(\beta_i - c_i) \ge 1$ |
| **Theorem 5** | `G_k_chain_rule` | 5446 | Exact entropy chain-rule identity for input partition $C = f(X)$ |
| **Theorem 5** | `G_k_common_component_approx` | 5657 | Noisy common-component functional bound |
| **Theorem 5** | `M_common_component_approx` | 6667 | Noisy common-component optimized-value bound |
| **Theorem 5** | `condEntCY_le_fano` | 5811 | Fano's inequality $H(C \mid Y_i) \le h(e_i) + e_i\log(L - 1)$ |
| **Theorem 5** | `G_k_common_component_exact` | 5970 | Exact single-component decomposition $M_k(T) = \max_c M_k(T^{(c)})$ |
| **Theorem 5** | `G_k_common_component_exact_card` | 6767 | Exact decomposition with restricted-channel cardinality bounds |
| **Theorem 6** | `entN_tv_continuity` | 7004 | Maximal-coupling + Fano entropy TV-continuity |
| **Theorem 6** | `G_k_tv_continuity` | 7484 | Sharp $L_*$ uniform functional TV-continuity |
| **Theorem 6** | `M_tv_continuity` | 7636 | Sharp $L_*$ value-function TV-continuity |
| **Theorem 6** | `surrogate_optimizer_guarantee` | 7656 | $2L_*$ surrogate optimizer suboptimality certificate |
| **Proposition 3** | `continuity_modulus_sharp` | 10701 | Exact sharpness of $L_*$ at $M_k$ and $M_\infty$ levels |
| **Proposition 4** | `surrogate_factor_two_sharp` | 11128 | Exact factor-2 sharpness of surrogate optimizer certificate |
| **Theorem 7** | `tensor_power_receiverRank` | 8170 | Exact tensor-power receiver rank $r_i^n$ |
| **Theorem 7** | `tensor_power_commonObsDim` | 8182 | Exact tensor-power common-observable scaling $(d_S + 1)^n - 1$ |
| **Theorem 7** | `G_k_tensor_power_cardinality_reduction` | 8216 | Multi-letter cardinality bound $\sum r_i^n - (d_S + 1)^n + 1$ |
| **Theorem 8** | `G_k_tensor_power_tv_continuity` | 8635 | Sharp $n \cdot L_*$ tensor-power functional continuity |
| **Theorem 8** | `M_tensor_power_tv_continuity` | 8981 | Block-length-independent normalized value continuity |
| **Theorem 8** | `M_reg_tv_continuity` | 9083 | Regularized dual multi-letter continuity |
| **Corollary 3** | `deterministic_tensorizes` | 9515 | Exact tensorization of deterministic broadcast channels |
| **Corollary 3** | `near_deterministic_nonadditivity_bound` | 9961 | Near-deterministic dual non-additivity bound |
| **Lemma 2** | `noisy_product_tensorizes` | 10333 | Exact tensorization of component-separated channels |
| **Lemma 2** | `near_noisy_product_nonadditivity_bound` | 10656 | Near-component-separated dual non-additivity bound |
| **Theorem 9** | `marton_sum_rate_tv_continuity` | 12078 | 2-receiver Marton sum-rate TV-continuity |
| **Theorem 10** | `marton_sum_rate_nonadditivity_bound` | 12246 | Marton sum-rate non-additivity gap bound |

Kernel `#print axioms` output (all 35 source theorems strictly `[propext, Classical.choice, Quot.sound]`):
```text
'CoupledKLCardinality.G_gen_cardinality_reduction_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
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
'CoupledKLCardinality.surrogate_factor_two_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.common_obs_noisy_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.marton_sum_rate_tv_continuity' depends on axioms: [propext, Classical.choice, Quot.sound]
'CoupledKLCardinality.marton_sum_rate_nonadditivity_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## References

1. P. Gács and J. Körner, "Common information is far less than mutual information," *Problems of Control and Information Theory*, vol. 2, no. 2, pp. 149–162, 1973.
2. K. Marton, "The capacity region of deterministic broadcast channels," in *Transactions of the 1977 International Symposium on Information Theory (ISIT)*, pp. 243–248, Paris-Cachan, France, 1977.
3. M. S. Pinsker, "Capacity of noiseless broadcast channels," *Problemy Peredachi Informatsii*, vol. 14, no. 2, pp. 28–34, 1978.
4. K. Marton, "A coding theorem for the discrete memoryless broadcast channel," *IEEE Transactions on Information Theory*, vol. 25, no. 3, pp. 306–311, May 1979.
5. D. Leung and G. Smith, "Continuity of quantum channel capacities," *Communications in Mathematical Physics*, vol. 292, pp. 201–215, 2009 (`arXiv:0810.4931`, DOI: `10.1007/s00220-009-0833-1`).
6. A. A. Gohari and V. Anantharam, "Evaluation of Marton's inner bound for the general broadcast channel," *IEEE Transactions on Information Theory*, vol. 58, no. 2, pp. 608–619, Feb. 2012 (`arXiv:0904.4541v3`).
7. A. Gohari, C. Nair, and V. Anantharam, "On Marton's inner bound for broadcast channels," in *Proc. IEEE International Symposium on Information Theory (ISIT)*, pp. 581–585, 2012 (`arXiv:1202.0898v1`).
8. C. Nair, "Upper concave envelopes and auxiliary random variables," *International Journal of Advances in Engineering Sciences and Applied Mathematics*, vol. 5, no. 1, pp. 12–20, Mar. 2013 (DOI: `10.1007/s12572-013-0081-7`).
9. V. Anantharam, A. Gohari, and C. Nair, "Improved cardinality bounds on the auxiliary random variables in Marton's inner bound," in *Proc. IEEE International Symposium on Information Theory (ISIT)*, pp. 1272–1276, 2013 (DOI: `10.1109/ISIT.2013.6620431`).
10. Y. Geng, A. Gohari, C. Nair, and Y. Yu, "On Marton's inner bound and its optimality for classes of product broadcast channels," *IEEE Transactions on Information Theory*, vol. 60, no. 1, pp. 22–41, Jan. 2014 (`arXiv:1105.5438`).
11. A. Gohari, A. El Gamal, and V. Anantharam, "On Marton's inner bound for the general broadcast channel," *IEEE Transactions on Information Theory*, vol. 60, no. 7, pp. 3748–3762, Jul. 2014.
12. V. Anantharam, A. Gohari, and C. Nair, "On the evaluation of Marton's inner bound for two-receiver broadcast channels," *IEEE Transactions on Information Theory*, vol. 65, no. 3, pp. 1361–1371, Mar. 2019 (DOI: `10.1109/TIT.2018.2880241`).
13. M. A. Alhejji and G. Smith, "A tight uniform continuity bound for equivocation," in *Proc. IEEE International Symposium on Information Theory (ISIT)*, 2020 (`arXiv:1909.00787`).
14. A. Gohari, Y. Liu, and C. Nair, "A conjecture regarding the optimizers of Marton's inner bound for the two-receiver broadcast channel," presented at *IEEE International Symposium on Information Theory (ISIT)*, 2025.
15. M. Huang, Y. Liu, and Y. Liu, "Sub-optimality of Marton's inner bound for the two-receiver broadcast channel," `arXiv:2608.19869`, 2026.

---

*AI-Assistance Disclosure:* This manuscript and its accompanying Lean 4.33.1 formalization (`BroadcastCardinality/GeneralizedCardinalityReduction.lean`) were developed in an AI-assisted research workflow, where AI systems assisted with proof exploration, generalization, primary-source literature verification, exposition drafting, and Lean 4 tactic engineering under human research direction and pre-submission referee audit. Every mathematical claim presented in Theorems 1–10, Lemmas 1–2, Corollaries 1–3, and Propositions 1–4 (35 principal formal declarations in total) has been mechanically verified end-to-end by the independent Lean 4.33.1 kernel and `lake env leanchecker` with zero `sorry`, zero custom axioms, and axiom footprints strictly limited to `[propext, Classical.choice, Quot.sound]`.
