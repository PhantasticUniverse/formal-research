# Disproving the Optimality of Marton's Inner Bound in Lean 4 (`itp-broadcast-channel`)

**Problem ID:** `itp-broadcast-channel`  
**Result:** Complete, unconditional, single-file, kernel-verified Lean 4 **disproof** (`OMA.disproof : ¬ (type_of% @OMA.S_itp_broadcast_channel.main)`)  
**Submission:** PR `#219171` (`https://github.com/lefttosolve2/open-math-agents/pull/219171`, PR head commit `583e067cca`, merge commit `a199c4cf`; **PASSED upstream GitHub Actions `check`, `conclusion: SUCCESS`**), `511.3 KiB` (`523,526` bytes, `7,379` lines, `< 512 KiB` cap), `tools/lint.py` `"ok": true`  
**Axioms:** `[propext, Classical.choice, Quot.sound]` — zero `sorry`, zero `admit`, zero `native_decide`, zero extra axioms (verified via clean-room `leanchecker` and axiom walker on the committed artifact SHA-256 `ab7620d7787a299dc3aadc675948e73862eea9a7e40e2547fd7aadafe1fd8daf` at head `583e067cca` / merge `a199c4cf`).

> **Core Formalization Contribution & Attribution:** The mathematical counterexample (together with a directed-MPFR certificate for the explicit lift and a Lean 4 formalization of HLL Thm. 2, Prop. 3, and Thm. 4 constraint removal at [`yanxiaoliu-mike/Suboptimality_Marton`](https://github.com/yanxiaoliu-mike/Suboptimality_Marton), Dec. 3–4, 2026) is due to Huang, Liu, and Liu (`arXiv:2608.19869`; see also OMA review issue `#221519`, which classifies `#219171` as a formalization of an already-published disproof). Independently, Gökhan Mergen ([`agentic-information-theory`](https://github.com/gokhanmergen/agentic-information-theory/tree/main/paper/hll-independent-verification), certificate committed Nov. 28, 2026 UTC, manuscript dated Dec. 3, 2026) certified a tighter numerical one-letter bound via exact-integer/Arb ball arithmetic and kernel-checked the HLL 2-letter witness, lifting bound, and conditional disproof in Lean 4 by Dec. 4, 2026, leaving the one-letter bound open inside Lean; prior Lean formalizations of Marton achievability also appeared (Nov. 28 and Dec. 1, 2026, including OMA PR `#118392`). Furthermore, an earlier independent, valid kernel-checked disproof of the same frozen statement was submitted as OMA PR `#171042` by `@Balllvin` on Dec. 2, 2026 (also ending in `OMA.disproof`, passing Lean 4.33.1 + `leanchecker` with standard axioms; left unmerged only because `#219171` merged first and `#171042` was 3.94% shorter rather than the required 5% displacement threshold). `#219171` is therefore an independent complete kernel-checked disproof and the first *merged* upstream submission, not the first submitted. Our Part C2 provides a **pure-kernel machine-checked certificate** (`o5`) proving $G_T(q) \le -1.0647120$ on the reduced domain ($|U| + |V| \le 4$, deterministic $X = f(U, V)$) via a 4th-order Taylor/Sylvester local concavity box and a 13,012-leaf rational branch-and-bound certificate verified strictly inside the Lean 4 kernel; combining `o5` with Part C1's derivative-free cardinality reduction (`qx`, built on Gohari–Anantharam 2012's finite-displacement KL remainder identity) yields an unconditional, end-to-end kernel-verified disproof.

---

## 1. The Problem Statement and Strategic Turning Point

The conjecture formalized in `OMA.S_itp_broadcast_channel.main` asserts that for every finite-alphabet two-receiver discrete memoryless broadcast channel $W : \mathcal{X} \to \Delta(\mathcal{Y}_1 \times \mathcal{Y}_2)$, the operational capacity region $\mathcal{C}(W)$ coincides with Marton's inner bound $\mathcal{M}(W)$ (with common auxiliary $Q$ and private auxiliaries $U, V$):

$$\forall\, k_X, k_{Y_1}, k_{Y_2} \in \mathbb{N},\; \forall\, W : \mathrm{Fin} k_X \to (\mathrm{Fin} k_{Y_1} \times \mathrm{Fin} k_{Y_2}) \to \mathbb{R},\quad \mathrm{IsBC}(W) \implies \mathrm{bcCapacityRegion}(W) = \mathrm{martonInnerBound}(W).$$

For nearly five decades after Marton (1979), it remained open whether Marton's single-letter inner bound is universally tight for all two-receiver discrete memoryless broadcast channels. A 2026 preprint by Huang, Liu, and Liu (*arXiv:2608.19869*) constructed an explicit $3$-input, $3 \times 3$-output **base channel** $W_0$ where Marton's inner bound strictly fails to tensorize **under an input-distribution constraint**, and then applied a **gradient-shaping / constraint-removal construction** (Theorem 4) to produce a finite **enlarged unconstrained broadcast channel** on which $\frac{1}{2}\mathcal{M}(W^{\otimes 2})$ strictly exceeds $\mathcal{M}(W)$ in sum-rate.

### Key Formalization Shortcut: Bypassing the Coding Theorem
A direct proof that $\frac{1}{2}\mathcal{M}(W^{\otimes 2}) \subseteq \mathcal{C}(W)$ for any discrete memoryless broadcast channel $W$ would ordinarily rely on Marton's random-coding achievability theorem (which has itself been formalized in Lean 4 by Mergen in `Bridge/MartonCoding.lean` and by `@Balllvin` in OMA PR `#118392`). To keep our single-file disproof compact, assuming the universal statement `hmain` for contradiction gives **both** equalities for free for any finite channel $W$ (and in particular for the enlarged unconstrained channel $W_{\mathrm{ext}}$):

1. $\mathcal{C}(W) = \mathcal{M}(W)$ (applied to $W$), and
2. $\mathcal{C}(W^{\otimes 2}) = \mathcal{M}(W^{\otimes 2})$ (applied to the $2$-letter product channel $W^{\otimes 2}$).

By elementary block-length doubling of operational codes (any $(n, \varepsilon)$-code for $W^{\otimes 2}$ is immediately a $(2n, \varepsilon)$-code for $W$ at half the rate), $\frac{1}{2}\mathcal{C}(W^{\otimes 2}) \subseteq \mathcal{C}(W)$ holds unconditionally. Combining this with (1) and (2) yields

$$\frac{1}{2}\mathcal{M}(W^{\otimes 2}) \subseteq \mathcal{M}(W),$$

so exhibiting a single $2$-letter Marton witness strictly outside the $1$-letter Marton region on $W = W_{\mathrm{ext}}$ refutes `hmain` without formalizing any random-coding achievability theorem.

---

## 2. End-to-End Proof Architecture

The ternary **base channel** $W_0$ has $|\mathcal{X}| = |\mathcal{Y}| = |\mathcal{Z}| = 3$ with exact rational transition matrices $T_Y, T_Z$ scaled by $D_{12} = 10^{12}$, weight $\alpha_0 = 546388044486 / 10^{12}$, and linear shaping vector $a = (0, -393210549796, -149290191142) / 10^{12}$ (all entropies in the internal optimization are in nats; the final rate comparison is invariant under the $\log 2$ factor).

The single-file disproof is organized into four modular mathematical pillars:

### Part A — Two-Letter Operational Tensorizability Bridge
We formalize the $2$-letter product channel $W^{\otimes 2}$ on $\mathrm{Fin} k_X \times \mathrm{Fin} k_X \to (\mathrm{Fin} k_{Y_1} \times \mathrm{Fin} k_{Y_1}) \times (\mathrm{Fin} k_{Y_2} \times \mathrm{Fin} k_{Y_2})$ and prove `marton_two_letter_le_one_letter`: under `hmain`, every rate pair $(R_1, R_2) \in \mathcal{M}(W^{\otimes 2})$ satisfies $(R_1 / 2, R_2 / 2) \in \mathcal{M}(W)$. In particular, the Marton sum-rate functional on $W^{\otimes 2}$ is bounded by twice the $1$-letter Marton sum-rate supremum on $W$.

### Part B — Theorem 4 Constraint Removal and Enlarged Unconstrained Channel
To convert the constrained $3$-input base channel $W_0$ into a genuine **unconstrained** counterexample broadcast channel $W_{\mathrm{ext}}$ (eliminating the input-distribution constraint by adjoining an auxiliary channel extension that enforces the linear shaping gradient $a \in \mathbb{R}^3$), we formalize the Huang–Liu–Liu constraint-removal theorem (`arXiv:2608.19869`, Theorem 4; compacted declaration `wd` at line 1925). Concretely, in the Lean proof $W_{\mathrm{ext}}$ has input alphabet $\mathcal{X}' = \mathrm{Fin}\, 3 \times \mathrm{Fin}\, N$ (size $3N$) and receiver output alphabets $\mathcal{Y}_1' = \mathcal{Y}_2' = \mathrm{Option}(\mathrm{Fin}\, 3) \times (\mathrm{Fin}\, 3 \oplus \mathrm{Option}(\mathrm{Fin}\, N))$ (size $4(N + 4)$ each), for a sufficiently large finite integer $N = n + 2 \ge 2$ obtained from the asymptotic limit $\log N \to \infty$:
- For the fixed scalar $\alpha_0 \in (0, 1)$, shaping vector $a \in \mathbb{R}^3$, and reference input distribution $p^* \in \Delta_3$, let
  $$G_T(q) := (1-\alpha_0)H(Y) + \alpha_0 H(Z) + H(U,V) - H(U,Y) - H(V,Z) + \mathbb{E}_q[a(X)].$$
- Combined with the reference input distribution $p^*$, the matching gradient-shaping conditions, and the strict $2$-letter witness inequality (Part D), certifying $G_T(q) \le B$ for every finite auxiliary distribution $q(u, v, x)$ (with common auxiliary $Q$ eliminated by convexity) bounds the minimum of the two Marton sum-rate branches $\min\{I(Q,U;Y) + I(V;Z|Q) - I(U;V|Q),\; I(U;Y|Q) + I(Q,V;Z) - I(U;V|Q)\}$ above by $\mathrm{UB}(B, p^*)$ on $W_{\mathrm{ext}}$, while the $2$-letter witness on $W_{\mathrm{ext}}^{\otimes 2}$ strictly exceeds $2 \cdot \mathrm{UB}(B, p^*)$ on both branches simultaneously.

### Part C1 — Zero-Second-Derivative Proof of Anantharam–Gohari–Nair (2019)
A central difficulty in certifying $\sup_{k_U, k_V, q} G_T(q) \le B$ is that the auxiliary alphabets $(U, V)$ are unbounded in size and $X$ need not be a deterministic function of $(U, V)$. Anantharam, Gohari, and Nair (2019) proved that for any channel with $|\mathcal{X}| = 3$, the supremum of $G_T$ is achieved by a distribution satisfying:

1. **Deterministic input:** $X = f(U, V)$ almost surely (via convexity of $G_T$ in the conditional distribution $p(x \mid u, v)$ with fixed marginals on $(U, V)$), and
2. **Sharp cardinality bound:** $|U| + |V| \le |\mathcal{X}| + 1 = 4$.

Rather than formalizing second-order Hessian analysis on the manifold of joint PMFs, we give a **derivative-free proof**—building on Gohari and Anantharam's (2012, `arXiv:0904.4541`, Lemma 2(3)) exact finite-displacement entropy identity—of the Anantharam–Gohari–Nair (ISIT 2013; IEEE T-IT 2019) perturbation theorem in Lean 4:
- At any global maximizer $q^*$ with minimal $|U| + |V|$ (after first reducing $|U|, |V| \le 3$ via `G_T_reduce_le_3`), if $|U| + |V| \ge 5$ (including the $3 \times 2$ case), a **coupled two-sided** rank-nullity count on $L : \mathbb{R}^{|U| + |V|} \to \mathbb{R}^4$,
  $$(\varphi, \psi) \longmapsto \Bigl(\sum_{u,v} q^*(u,v,x)\,(\varphi(u) - \psi(v))\text{ for }x \in \mathrm{Fin} 3,\;\; \sum_u p_U(u)\,\varphi(u)\Bigr),$$
  yields a nonzero pair $(\varphi, \psi)$ with $\sum_u p_U(u)\varphi(u) = \sum_v p_V(v)\psi(v) = 0$ whose $U$-row perturbation $q_\varepsilon^U(u,v,x) = (1 + \varepsilon\varphi(u))q^*(u,v,x)$ and $V$-column perturbation $q_\varepsilon^V(u,v,x) = (1 + \varepsilon\psi(v))q^*(u,v,x)$ induce the **same** marginal shift on $p_X$ (and hence on $p_Y$ and $p_Z$).
- Using the exact elementary remainder $r(t) = (1+t)\log(1+t) - t$ (satisfying $0 \le r(t) \le t^2$ on $[-1, \infty)$), first-order stationarity $dG_U(q^*, \varphi) = 0$ and $dG_V(q^*, \psi) = 0$ is proved purely algebraically (`dG_U_eq_zero_of_max`, zero calculus). Crucially, $q_\varepsilon^U$ is **not** assumed to preserve $p_{V,Z}$: instead, convexity of $r$ via Jensen's inequality (`jensen_rFun_VZ`) gives $\sum_z p(z)\,r(\varepsilon \bar\varphi_Z(z)) \le \sum_{v,z} p(v,z)\,r(\varepsilon \bar\varphi_{V,Z}(v,z))$ (and symmetrically for $q_\varepsilon^V$ on $(U, Y)$).
- Combining the two perturbations cancels the linear and $p_Y, p_Z$ terms so that at least one of $q_\varepsilon^U$ or $q_\varepsilon^V$ stays $\ge G_T(q^*)$ all the way to the simplex boundary where some $u$-row or $v$-column hits zero, contradicting minimality of $|U| + |V|$ and forcing $|U| + |V| \le 4$ (followed by `G_T_deterministic_reduction` to make $X = f(U, V)$).

### Part C2 — Certified Global Upper Bound $G_T(q) \le -1.0647120$
With $|U| + |V| \le 4$ and $X = f(U, V)$, the global supremum reduces to three regimes:

1. **$1 \times 3$ and $3 \times 1$ branches ($|U| = 1$ or $|V| = 1$):** Closed via exact rational triangle-subdivision trees on the $2$-simplex $\Delta_3$ using interval-certified $\log$ bounds (`logBounds9`, `nmlBounds9`).
2. **$2 \times 2$ non-surjective maps ($|f(\mathrm{Fin} 2 \times \mathrm{Fin} 2)| \le 2$):** If $f$ misses some input symbol $x_{\text{miss}} \in \mathrm{Fin} 3$, re-applying the Part C1 perturbation argument on the compact face $\{q : q(\cdot, \cdot, x_{\text{miss}}) = 0\}$ reduces $|U| + |V|$ to $\le 3$ (i.e., $1 \times 2$ or $2 \times 1$), collapsing all $45$ non-surjective maps directly to the already-certified $1 \times 3$ and $3 \times 1$ bounds.
3. **$2 \times 2$ surjective maps ($36 \to 9$ canonical orbits):** Modulo the $4$-element $U$/$V$-relabeling symmetry group $\mathbb{Z}_2 \times \mathbb{Z}_2$, the $36$ surjective maps $\mathrm{Fin} 2 \times \mathrm{Fin} 2 \to \mathrm{Fin} 3$ partition into $9$ canonical representatives:
   - **6 easy maps** (`0121`, `0122`, `0112`, `0221`, `0012`, `0102`): large margin to $B = -1.0647120$, certified in `1,236` simplex leaves total.
   - **2 medium maps** (`0212`, `0211`): optima with gaps $\approx 1.5 \times 10^{-4}$, certified in `2,551` and `3,185` simplex leaves.
   - **1 tight map** (`0120`): writing $G^* := \sup_q G_T(q)$, Huang et al.'s candidate attains $G_T \approx -1.064713409443$, so together with our certified upper bound $B = -1.0647120$ we have $-1.064713409443 \lesssim G^* \le -1.0647120$ and an upper bound on the optimality gap of $0 \le B - G^* \lesssim 1.41 \times 10^{-6}$ (our local Hessian box is centered nearby at $p_{\mathrm{ctr}} \approx (0.01439, 0.15469, 0.14499, 0.68593)$, where $G_T \approx -1.064717829$, and encloses the entire tight neighborhood).

#### Two Crucial Algorithmic Breakthroughs in Part C2
- **Local 3D Hessian-Concavity Box (`box0120`):** Near the `0120` peak, $g_{2\times 2}$ is strictly concave in rotated eigen-coordinates $y \in \mathbb{R}^3$ (max eigenvalue $\approx -0.094$ on a wide neighborhood). We formalized a $4$th-order Taylor + Sylvester positive-definiteness interval verifier (`checkSubBox0120`) that certifies the entire tight neighborhood around the peak in just **538 sub-boxes** (8 depth-3 stream certificates), completely eliminating fine subdivision around the $\lesssim 1.41 \times 10^{-6}$ margin.
- **4.28× Leaf-Count Collapse via 116-Mode Weighted-Centroid Variational $r$:** On tetrahedra touching the boundary $p_i = 0$, the variational mutual-information bound $-I(U;V) \le -\sum_i p_i \log r_i - 1 + \sum_i p_{u(i)} p_{v(i)} r_i$ suffered $O(10^{-3})$ slack when $r$ was evaluated only at the unweighted centroid $c$. Because `checkGibbsC_sound` holds for *any* positive rational $r$, generalizing $r$ to 29 weighted centroids $\times$ 4 blends (116 modes, Huffman-encoded in the certificate bitstream with zero additional proof obligations) collapsed the total $2\times 2$ simplex count from **55,740 leaves down to 13,012 leaves** (6 easy maps: $1{,}425 \to 1{,}236$; `0212`: $11{,}205 \to 2{,}551$; `0211`: $14{,}047 \to 3{,}185$; `0120`: $29{,}063 \to 6{,}040$), cutting the certificate payload to **26.9 KiB** of packed hex words.

### Part D — Certified Explicit 2-Letter Rational Witness
On the ternary **base channel** $W_0^{\otimes 2}$, we construct an explicit $2$-letter joint distribution $P^* = \mu P_0 + (1 - \mu) P_1$ on $(\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2) \times \mathrm{Fin}\, 4 \times \mathrm{Fin}\, 4 \times (\mathrm{Fin}\, 3 \times \mathrm{Fin}\, 3)$ with rational weight $\mu = 28951 / 100000$ and exact integer numerators scaled by $10^{12}$. Using a $6$-term $\mathrm{atanh}$ rational logarithm enclosure (`logBoundsInt`, verified via monotonicity and explicit derivative remainder $(25/156)t^{13}$ on $[0, 1/5]$), Lean's kernel certifies both $2$-letter Marton sum-rate inequalities strictly above $2 \cdot \mathrm{UB}(-1.0647120, p^*)$ by pure `decide`; Part B's constraint-removal theorem (`wd`) then lifts this strict separation onto the enlarged unconstrained channel $W_{\mathrm{ext}}$, establishing the contradiction with Part A + Part C.

---

## 3. Kernel Verification Engineering

To keep verification strictly inside the Lean 4 kernel (zero `native_decide`, zero external oracles) while meeting practical CI resource limits:
- **Pure-kernel fast logarithm (`nmlNatLoB`):** Replacing `Decidable`/`ite` branches and double table lookups in `negLogNat`/`nmlNatLo`/`nmlNatHi`/`fastLogLo9` with pure `cond (Nat.ble ...)` dispatch, a single-lookup 128-entry pair table `(v₀, v₁ - v₀)`, and a fast `< 256` `fastLog2B` path achieved a **3.3× pure-kernel reduction speedup** with bit-for-bit identical output.
- **Balanced literal-root chunking:** Splitting the $2\times 2$ branch-and-bound trees into balanced subtrees with literal `TetC` roots (verified at depth-1 split junctions by `decide`) eliminated call-by-name WHNF depth blowup.
- **Single-file compaction (`710.55 KiB → 508.62 KiB`):** The initial assembled single-file proof (`727,599` bytes = `710.55 KiB`) exceeded the repository's `512 KiB` single-file lint limit (with zero other errors). Because only `26.9 KiB` was packed certificate data and `683.6 KiB` was Lean source text, structural proof golfing across the five largest modules combined with safe mechanical compaction (reducing per-lemma `maxHeartbeats` directives down to two local directives, shortening internal namespaces/declarations/local binders—note that the descriptive helper names in Sections 2–3 above refer to the pre-compaction source, while the crosswalk below maps the compacted file—and factoring repeated certificate constants, leaving all computable definitions and public APIs untouched) reduced the single file by **`201.93 KiB` (`206,776` bytes, `-28.4%`)** to **`520,823` bytes (`508.62 KiB`, `7,271` lines, `3,465` bytes below the `512 KiB` cap)**.
- **Memory-optimized verification (`583e067cca`, `~10.4–10.8 GiB` peak RSS, `~12–15 min` wall time depending on hardware):** The initial compacted commit (`b4f7f407ff`, `508.62 KiB`) peaked at `17.17 GiB` RSS under `lean -j 4`, exceeding 16 GiB CI runners due to (i) a `19.5 GiB` equational-compiler blowup from `unfold verifyTetBits` on a 4-deep nested `match`/`if` function and (ii) parallel `Elab.async` `decide` spikes. Factoring `verifyTetStep` / `verifyTetLeaf` with `change ... at h` (zero `unfold`) and wrapping all 129 heavy `decide` chunks in `PLift`-typed synchronous `def`s cut private heap footprint by **3.2×** (`20.39 GiB → 6.35 GiB` on Apple Silicon; `10.42 GiB` peak RSS / `12m 18s` locally, `10.81 GiB` peak RSS / `15m 04s` in independent Linux replay, and `leanchecker` passing in `824 s` at `8.39 GiB` peak RSS), fitting comfortably within standard 16 GiB CI runners (`523,526` bytes = `511.3 KiB`, `7,379` lines), with `tools/lint.py` `"ok": true, "errors": []`, **0 errors, 0 warnings, 0 `sorry`**, and clean standard axioms `[propext, Classical.choice, Quot.sound]` across all 1,442 constants walked by `leanchecker`.

### Compacted Declaration Crosswalk (`583e067cca`)

To aid independent scholarly review of the compacted submission (`proofs/itp-broadcast-channel.lean` at commit `583e067cca`, `7,379` lines, upstream CI `check` passed), the table below maps the mathematical components in this report to their exact compacted declarations:

| Mathematical component | Compacted Lean declaration | Line |
|---|---|---:|
| Part A — Two-letter operational tensorizability bridge | `vO` | 456 |
| Part B — Theorem 4 constraint removal & enlarged channel $W_{\mathrm{ext}}$ ($3N \to 4(N{+}4) \times 4(N{+}4)$) | `wd` | 1925 |
| Assembly of contradiction (Parts A, B, C1, D given Part C2) | `qx` | 3685 |
| Part C2 — Certified upper bound over the reduced domain ($|U|+|V|\le 4$, deterministic $X=f(U,V)$) | `o5` | 7375 |
| Main single-file disproof (`¬ type_of% @OMA.S_itp_broadcast_channel.main`) | `OMA.disproof` | 7379 |

---

## 4. Research Spin-Off: From Part C1 to a Standalone Geometric Theory

A notable outcome of this formalization is that the **coupled-KL finite-displacement perturbation method** developed for Part C1 (originally designed merely to avoid second-order Hessians in Lean) turned out to be substantially more general than the $|\mathcal{X}| = 3$ Marton channel needed here. Extracting and generalizing that proof mechanism produced a standalone, kernel-verified research manuscript (`papers/broadcast-cardinality/README.md` and `papers/broadcast-cardinality/BroadcastCardinality/GeneralizedCardinalityReduction.lean`) establishing:

1. **Additive weight threshold & receiver-rank geometry:** Generalizing to arbitrary finite alphabets, $k$ receivers, and the weaker additive condition $\sum_{i \in S} (\beta_i - c_i) \ge 1$, replacing $|\mathcal{X}| + 1$ with individual receiver-rank bounds $|U_i| \le r_i$ and simultaneous weighted-average common-observable subset bounds $\sum_{i \in S} |U_i| \le \sum_{i \in S} r_i - d_S$ (with exact sharpness on product channels).
2. **Gács–Körner common-component decomposition:** Exact block decomposition $M(T) = \max_c M(T^{(c)})$ when receivers share a deterministically recoverable component $C = f(X)$, plus noisy Fano robustness when $C$ is imperfectly recoverable.
3. **Provably sharp TV continuity & multi-letter tensor-power geometry:** A sharp total-variation continuity modulus $L_*(T, \widehat T) = \sum_j \max\{\beta_j, c_j, \beta_j - c_j\} F_{d_j}(\varepsilon_j)$, exact tensor-power scaling $\sum_{i \in S} |U_i^{(n)}| \le \sum_{i \in S} r_i^n - (d_S + 1)^n + 1$, block-length-independent regularized continuity $|M_\infty(T) - M_\infty(\widehat T)| \le L_*$, and exact tensorization of deterministic and component-separated (parallel point-to-point) channels—closing the circle back to Marton's non-tensorizability question via the quantitative gap bound $0 \le M_\infty(T) - M_k(T) \le 2 L_*(T, \widehat T)$.

---

## 5. References and Attribution

- **K. Marton (1979):** *A coding theorem for the discrete memoryless broadcast channel*, IEEE Transactions on Information Theory, **25**(3), 306–311.
- **A. El Gamal and Y.-H. Kim (2011):** *Network Information Theory*, Cambridge University Press (Chapter 8, Marton's inner bound with common auxiliary).
- **A. Gohari and V. Anantharam (2012):** *Evaluation of Marton's Inner Bound for the General Broadcast Channel*, IEEE Transactions on Information Theory, **58**(2), 608–619, DOI: `10.1109/TIT.2011.2169537` (second-derivative perturbation framework for Marton's inner bound).
- **V. Anantharam, A. Gohari, and C. Nair (2019):** *On the Evaluation of Marton's Inner Bound for Two-Receiver Broadcast Channels*, IEEE Transactions on Information Theory, **65**(3), 1361–1371, DOI: `10.1109/TIT.2018.2880241` (cardinality and determinism reduction $|U| + |V| \le |\mathcal{X}| + 1$).
- **A. Gohari, Y. Liu, and C. Nair (2025):** *A Conjecture Regarding the Optimizers of Marton's Inner Bound for the Two-Receiver Broadcast Channel*, IEEE International Symposium on Information Theory (ISIT), pp. 1–6, DOI: `10.1109/ISIT63088.2025.11195215`.
- **M. Huang, Y. Liu, and Y. Liu (Mian Huang, Yanxiao Liu, and Yi Liu, 2026):** *Sub-optimality of Marton's Inner Bound for the Two-Receiver Broadcast Channel*, `arXiv:2608.19869` (ternary base channel, Theorem 4 constraint-removal / enlarged unconstrained channel construction, and $2$-letter non-tensorizability witness).
- **G. Mergen (2026):** *An Independent Certificate for the One-Letter Bound in the Huang–Liu–Liu Counterexample to Marton's Inner Bound*, Manuscript, Dec. 3, 2026 (exact-integer/Arb ball-arithmetic certificate committed Nov. 28, 2026 UTC, and partial Lean 4 formalization in [`agentic-information-theory`](https://github.com/gokhanmergen/agentic-information-theory/tree/main/paper/hll-independent-verification)).
- **Problem Formalization Source:** `information-theory-problems` (`InfoTheory.Problems.BroadcastChannel`, adapted into `OMA.S_itp_broadcast_channel`).

*Disclosure:* This formalization and technical write-up were developed with AI assistance (autonomous mathematical strategy, Lean 4 formalization, and certificate optimization agents), with every mathematical step machine-checked end-to-end by the Lean 4.33.1 kernel.
