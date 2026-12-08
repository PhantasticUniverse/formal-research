# Quantum Sharpness of the Bell Locality Setting Bound for All $X, A, B \ge 2$

**Date:** 2026-12-08  
**Problem:** `sharp-quantum-bell-setting-bound` (Zambrini Cruzeiro & Gisin, `arXiv:2611.37893`, Sections 2.2 & 11)  
**Result:** **Proved in the affirmative for every integer triple $X, A, B \ge 2$**, with a complete, kernel-checked Lean 4 formalization (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

---

## 1. Theorem Statement

Let $X, A, B \ge 2$ be integers and set
$$K = A^X - X(A - 1).$$
Consider a bipartite Bell scenario in which Alice has $X$ measurement settings $x \in [X]$ with $A$ outcomes $a \in [A]$, and Bob has $K$ measurement settings $y \in [K]$ with $B$ outcomes $b \in [B]$.

**Theorem.** For every $X, A, B \ge 2$, there exists a finite-dimensional quantum behavior
$$p(a, b \mid x, y) = \mathrm{Tr}\!\left[\rho\,(M_{a \mid x} \otimes N_{b \mid y})\right]$$
that is **Bell-nonlocal** on all $K$ of Bob's settings ($S = [K]$) and **Bell-local** on every proper subset $S = [K] \setminus \{y_0\}$ ($y_0 \in [K]$), where the local hidden-variable model may depend on $y_0$.

This settles the open problem posed in Sections 2.2 and 11 of Zambrini Cruzeiro and Gisin (`arXiv:2611.37893`, 2026), who proved via Helly's theorem that $K$ Bob settings always suffice to detect nonlocality of any nonsignalling behavior and established sharpness of $K$ in the nonsignalling set (noting that $(X, A, B) = (2, 2, 2)$ is trivial from CHSH via Pironio), leaving the quantum case open for general $(X, A, B) \ne (2, 2, 2)$. Following the §10 reduction of Zambrini Cruzeiro and Gisin, once the tight facet families and their tie-uniqueness are established, constructing a single quantum violator of each facet suffices to obtain a sharp quantum behavior.

---

## 2. Proof Architecture

Our proof combines three elementary ingredients:

### 2.1 Tight Bell Facet Families Requiring All $K$ Bob Settings
We use the two explicit tight Bell inequalities $F(p) \ge 0$ constructed by Zambrini Cruzeiro and Gisin (`arXiv:2611.37893`, Sections 7–9):
1. **Case $X \ge 3$:** Partition Alice's deterministic response strings $\Omega = \{0, \dots, A - 1\}^X$ into $X$ pairwise-disjoint coordinate lines
   $$L_i = \{\alpha \in \Omega : \alpha_{i - 1} = 1 \text{ and } \alpha_j = 0 \text{ for all } j \notin \{i - 1, i\}\} \qquad (i \in \mathbb{Z}_X)$$
   together with all $A^X - A X$ uncovered strings as singleton cells, giving $|\mathcal{C}| = X + (A^X - A X) = K$ cells labeling Bob's settings. Each cell $C \in \mathcal{C}$ fixes a coordinate subset $J_C$ to prescribed values $c_j$, and defines the additive function $\ell_C(\alpha) = \sum_{j \in J_C} \mathbf{1}_{\alpha_j \ne c_j} - 1$. The outcome-lifted Bell functional is
   $$F_{\ge 3}(p) = 1 + \sum_{C \in \mathcal{C}} \sum_{b \ne 0} \left[(|J_C| - 1)\,p_B(b \mid C) - \sum_{j \in J_C} p(c_j, b \mid j, C)\right] \ge 0.$$
2. **Case $X = 2$:** Index Bob's $K = (A - 1)^2 + 1$ settings by nonzero outcome pairs $(i, j) \in \{1, \dots, A - 1\}^2$ together with a distinguished setting $*$. With $\ell_{i,j}(\alpha) = -\mathbf{1}_{\alpha_1 = i} + \mathbf{1}_{\alpha_2 = j}$ and $\ell_*(\alpha) = \mathbf{1}_{\alpha_1 \ne 0} + \mathbf{1}_{\alpha_2 \ne 0} - 1$, the outcome-lifted Bell functional is
   $$F_{= 2}(p) = 1 + (A - 2)\,p_A(a \ne 0 \mid 1) - p_A(a \ne 0 \mid 2) + \sum_{i,j = 1}^{A - 1} \sum_{b \ne 0} \bigl[-p(i, b \mid 1, (i, j)) + p(j, b \mid 2, (i, j))\bigr] + \sum_{b \ne 0}\bigl[p(a \ne 0, b \mid 1, *) + p(a \ne 0, b \mid 2, *) - p_B(b \mid *)\bigr] \ge 0.$$

### 2.2 Universal Two-Qubit Quantum Violator ($F(q) = (1 - \sqrt{2})/2 < 0$)
In **both** cases ($X \ge 3$ and $X = 2$), a single 2-qubit maximally entangled state $|\Phi^+\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$ ($d_A = d_B = 2$) with real rank-1 projective measurements violates $F(p) \ge 0$ by the **exact same constant** $(1 - \sqrt{2})/2 < 0$, independent of $X, A, B$:
- **Alice's POVMs on $\mathbb{C}^2$:** Embed the Pauli-$Z$ eigenprojectors $(P_{Z+}, P_{Z-})$ into outcomes $(0, 1)$ of setting $x = 1$, embed the Pauli-$X$ eigenprojectors $(P_{X+}, P_{X-})$ into outcomes $(0, 1)$ of setting $x = 2$ (with $M_{a \mid x} = 0$ for $a \ge 2$), and for $X \ge 3$ set all remaining settings $x \ge 3$ to the deterministic POVM $M_{0 \mid x} = I_2$, $M_{a \mid x} = 0$ ($a \ge 1$).
- **Bob's POVMs on $\mathbb{C}^2$** (supported on outcomes $b \in \{0, 1\}$ with $N_{b \mid y} = 0$ for $b \ge 2$):
  - For **$X \ge 3$:** Three cells intersect the 2D slice $\alpha_3 = \dots = \alpha_X = 0$ with $\alpha_1, \alpha_2 \in \{0, 1\}$: $L_2$ (fixing $\alpha_1 = 1$), $L_3$ (fixing $\alpha_1 = 0, \alpha_2 = 1$), and the all-zero singleton $C_0 = \{(0,\dots,0)\}$. Setting $N_{1 \mid L_2} = P_{Z-}$, $N_{1 \mid L_3} = Q_-$ (the $+\tfrac{1}{\sqrt{2}}$ eigenprojector of $\frac{Z - X}{2}$), $N_{1 \mid C_0} = Q_+$ (the $+\tfrac{1}{\sqrt{2}}$ eigenprojector of $\frac{Z + X}{2}$), and $N_{1 \mid C} = 0$ on all other cells yields
    $$F_{\ge 3}(q) = 1 - \frac{1}{2} - \frac{\sqrt{2}}{4} - \frac{\sqrt{2}}{4} = \frac{1 - \sqrt{2}}{2} < 0.$$
  - For **$X = 2$:** Setting $N_{1 \mid *} = Q_+$, $N_{1 \mid (1, 1)} = I_2 - Q_-$, $N_{1 \mid (1, j)} = I_2$ for all $j \ge 2$ (which cancels $(A - 2) p_A(a \ne 0 \mid 1) = (A - 2)/2$), and $N_{1 \mid (i, j)} = 0$ for all $i \ge 2$ yields
    $$F_{= 2}(q) = 1 + \frac{A - 2}{2} - \frac{1}{2} - \frac{A - 2}{2} - \frac{\sqrt{2}}{4} - \frac{\sqrt{2}}{4} = \frac{1 - \sqrt{2}}{2} < 0.$$

### 2.3 Pure Linear-Algebraic Affine-Span Locality (No Farkas or Polytope Machinery)
Let $V_{\mathrm{sat}}$ be the nonempty finite set of all deterministic local strategies $(f, g)$ saturating $F(\mathrm{det}(f, g)) = 0$, and let
$$p^\circ = \frac{1}{|V_{\mathrm{sat}}|} \sum_{(f, g) \in V_{\mathrm{sat}}} \mathrm{det}(f, g)$$
be their uniform average. Because deterministic behaviors are $1 \times 1$ quantum behaviors and the finite-dimensional quantum set is closed under convex combinations (via block-diagonal direct sums), both $p^\circ$ and every convex combination $p_\varepsilon = (1 - \varepsilon) p^\circ + \varepsilon q$ ($\varepsilon \in (0, 1]$) are finite-dimensional quantum.

Fix any omitted Bob setting $y_0 \in [K]$ and let $S = [K] \setminus \{y_0\}$. Passing to Collins–Gisin coordinates on $S$ (which injectively parameterize all nonsignalling behaviors on $S$), any affine functional on the nonsignalling space on $S$ takes the form $h(f) + \sum_{y \in S} \sum_{b \ne 0} \mathbf{1}_{g(y) = b} h_{y, b}(f)$ with additive functions $h, h_{y, b}$ on $\Omega$. We **prove directly in Lean** (not assumed as an axiom or external lemma) the tie-uniqueness theorem of Zambrini Cruzeiro and Gisin (Sections 7.3–7.4, 8.2–8.4, 9) for both cases ($X \ge 3$ and $X = 2$): any such functional vanishing on all $(f, g) \in V_{\mathrm{sat}}$ with zero coefficients on $y_0$ must be identically zero.

By finite-dimensional linear duality, the Collins–Gisin vectors of $\{\mathrm{det}(f, g)|_S : (f, g) \in V_{\mathrm{sat}}\}$ affinely span the entire nonsignalling coordinate space on $S$. Since $q$ is quantum (hence nonsignalling), there exist real coefficients $c_v(y_0)$ ($v \in V_{\mathrm{sat}}$) summing to $1$ such that
$$q|_S = \sum_{v \in V_{\mathrm{sat}}} c_v(y_0)\,\mathrm{det}(v)|_S.$$
Choosing the single uniform parameter
$$\varepsilon = \frac{1}{2 + \sum_{y_0 \in [K]} |V_{\mathrm{sat}}| \sum_{v \in V_{\mathrm{sat}}} |c_v(y_0)|} \in (0, \tfrac{1}{2}],$$
the behavior $p_\varepsilon = (1 - \varepsilon) p^\circ + \varepsilon q$ satisfies:
1. **Finite-dimensional quantum:** $p_\varepsilon$ is a convex combination of $p^\circ$ and $q$.
2. **Nonlocal on $[K]$:** $F(p_\varepsilon) = (1 - \varepsilon) \cdot 0 + \varepsilon \cdot \frac{1 - \sqrt{2}}{2} < 0$, whereas $F \ge 0$ on all local behaviors.
3. **Local on $S = [K] \setminus \{y_0\}$ for every $y_0 \in [K]$:** On $S$, $p_\varepsilon|_S = \sum_{v \in V_{\mathrm{sat}}} \left(\frac{1 - \varepsilon}{|V_{\mathrm{sat}}|} + \varepsilon c_v(y_0)\right) \mathrm{det}(v)|_S$, where every weight is strictly nonnegative and the weights sum to $1$.

---

## 3. Lean 4 Formal Verification (`lean/`)

The complete proof—including the finite-dimensional quantum set definitions, both tight Bell facet families, the universal 2-qubit violator, **tie-uniqueness for both $X \ge 3$ and $X = 2$**, and the linear-algebraic affine-span locality construction—is formalized as a standalone Lean 4 Lake project in [`lean/`](lean/) under `OMA.Physics.sharp_quantum_bell_setting_bound.main`:

- **Toolchain:** `leanprover/lean4:v4.33.1`
- **Pinned Mathlib commit:** `0df444a360eaa60ab8c11dca51a86af692955474`
- **Zero `sorry`**, **zero custom axioms**, **zero `native_decide`**, **zero warnings**.
- **Kernel axiom audit (`#print axioms`):**
  ```text
  'OMA.Physics.sharp_quantum_bell_setting_bound.main' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Compile time:** `~53 s` on 2 cores (with minimal targeted `Mathlib.*` imports; `leanchecker` clean on `SharpQuantumBellSettingBound.Proof`).

### Reproduce Locally

```bash
cd physics/sharp-quantum-bell-setting-bound/lean
lake exe cache get
lake build SharpQuantumBellSettingBound
lake env leanchecker SharpQuantumBellSettingBound.Proof
```

---

## References
- E. Zambrini Cruzeiro and N. Gisin (2026), *How many settings can a tight Bell inequality require?*, `arXiv:2611.37893`.
- J. F. Clauser, M. A. Horne, A. Shimony, and R. A. Holt (1969), *Proposed experiment to test local hidden-variable theories*, Phys. Rev. Lett. 23, 880–884.

*AI-assistance disclosure: The proof architecture, universal 2-qubit violator construction, and Lean 4 formalization were developed with AI assistance and verified end-to-end by the Lean 4 kernel (`v4.33.1`, standard axioms only).*
