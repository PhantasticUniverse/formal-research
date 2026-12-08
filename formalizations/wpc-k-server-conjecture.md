# Finite Determinantal Representation of $k$-Server Work Functions (`wpc-k-server-conjecture.R1.H1`)

## Summary

We present a complete, self-contained, machine-verified Lean 4 formalization of `wpc-k-server-conjecture.R1.H1`, the finite determinantal representation theorem for $k$-server work functions (a tagged strengthening of Theorem 2.4 of Coester–Koutsoupias–Zbysiński in the upstream reduction of the $k$-Server Conjecture).

*Context & Attribution:* This is the first *merged* proof of the `R1.H1` node (`PR #220592`, merged Dec. 8, 2026). The full deterministic $k$-server conjecture was formalized earlier (`lefttosolve2/open-math-agents#135450`, merged Dec. 2, 2026, using simultaneous rational specialization), and an earlier unmerged proof of this same `R1.H1` node is pending in batch PR `#187184` (Dec. 4, 2026). Our fresh-indeterminate construction follows Coester–Koutsoupias–Zbysiński's Lemma 2.1 (`arXiv:2609.15979`); it differs from `#135450`'s simultaneous-specialization route.

**Theorem (`OMA.solution`).** For every finite metric space $M$, every $k \ge 1$, every initial server configuration $\mathrm{initial} : \mathrm{Fin}\ k \to M$, every work function $W : \mathrm{List}\ M \to (\mathrm{Fin}\ k \to M) \to \mathbb{R}$ satisfying the standard initial matching and dynamic-programming recurrences
$$W([], X) = \min_{\sigma \in S_k} \sum_{i=0}^{k-1} d(\mathrm{initial}_i, X_{\sigma(i)}), \qquad W(h \mathbin{+\!+} [r], X) = \min_{i \in \mathrm{Fin}\ k} \bigl(W(h, X[i \mapsto r]) + d(X_i, r)\bigr),$$
and every request history $h : \mathrm{List}\ M$, there exist a field $K$, an additive valuation $v : K \to \mathrm{WithTop}\ \mathbb{R}$, and a family of vectors $q : M \to \mathrm{Fin}\ k \to \mathrm{Fin}\ k \to K$ such that:
1. **Canonical exactness:** for every configuration $X : \mathrm{Fin}\ k \to M$,
   $$v\!\left(\det\bigl(q(X_i, i, l)\bigr)_{l, i}\right) = W(h, X);$$
2. **Mixed-minor lower bound:** for every configuration $X : \mathrm{Fin}\ k \to M$ and every slot-tag assignment $\mathrm{tag} : \mathrm{Fin}\ k \to \mathrm{Fin}\ k$,
   $$W(h, X) \le v\!\left(\det\bigl(q(X_i, \mathrm{tag}_i, l)\bigr)_{l, i}\right).$$

---

## Proof Architecture

The self-contained formalization proceeds by induction on the request history $h : \mathrm{List}\ M$ (using classical choice and `noncomputable` algebraic constructions), working in fields of **Hahn series** $K = \mathrm{HahnSeries}\ \mathbb{R}\ F$ equipped with the canonical additive valuation $v = \mathrm{HahnSeries.addVal}\ \mathbb{R}\ F$ (the minimum exponent of a nonzero term). At each step, we adjoin fresh polynomial indeterminates to the coefficient field $F$ so that no cancellation can occur in the leading coefficient of any canonical determinant.

### 1. Exact Matrix Row-Projection Update (`det_row_update_eq_sum_updateCol`)

Let $K$ be any field, $A \in M_k(K)$, $u \in K^k$ with $u_{l_0} \ne 0$, and $\alpha \in K^k$. Define $B \in M_k(K)$ by replacing row $l_0$ with $u_{l_0} \alpha_i$ and subtracting $(u_l / u_{l_0}) \cdot (\text{row } l_0)$ from every other row $l \ne l_0$:
$$B_{l, i} = \begin{cases} u_{l_0} \alpha_i & (l = l_0), \\ A_{l, i} - \dfrac{u_l}{u_{l_0}} A_{l_0, i} & (l \ne l_0). \end{cases}$$
We prove the exact algebraic identity
$$\det(B) = \sum_{j=0}^{k-1} \alpha_j \cdot \det\bigl(A.\mathrm{updateCol}\ j\ u\bigr).$$
The proof uses multilinearity in row $l_0$ (`Matrix.det_updateRow_add`, `Matrix.det_updateRow_smul`) to expand $\det(B) = \sum_j \alpha_j \det(B^{(j)})$, where $B^{(j)}$ has row $l_0$ supported only at column $j$. Left-multiplying $C^{(j)} = A.\mathrm{updateCol}\ j\ u$ by the unitriangular elimination matrix $E$ (with $E_{l, m} = \delta_{l, m} - \mathbf{1}_{l \ne l_0 \wedge m = l_0} u_l / u_{l_0}$, proved directly to satisfy $\det(E) = 1$) zeroes column $j$ outside row $l_0$ while making all $(l \ne l_0, i \ne j)$ entries match $B^{(j)}$. Comparing the Leibniz expansions (`Matrix.det_apply`) term-by-term shows $\det(B^{(j)}) = \det(E C^{(j)}) = \det(C^{(j)})$ with no sign factor.

### 2. Hahn-Series Functoriality and Valuation Helpers

For any injective ring homomorphism $f : F \to F'$ between fields, we construct `mapRingHom f : HahnSeries ℝ F →+* HahnSeries ℝ F'` and prove that it is injective (`mapRingHom_injective`) and preserves `HahnSeries.addVal` (`addVal_mapRingHom`), along with ultrametric sum bounds (`addVal_sum_ge`) and leading-coefficient exactness (`addVal_eq_of_ge_and_coeff_ne_zero`).

### 3. Base Case $h = []$ (`base_det_coeff_ne_zero`)

Set $F_0 = \mathrm{FractionRing}(\mathrm{MvPolynomial}\ (M \times \mathrm{Fin}\ k \times \mathrm{Fin}\ k)\ \mathbb{Q})$ and
$$q_0(x, \mathrm{tag}, l) = t^{d(\mathrm{initial}_l, x)} \cdot X_{(x, \mathrm{tag}, l)} \in \mathrm{HahnSeries}\ \mathbb{R}\ F_0.$$
Every permutation term $\sigma \in S_k$ in $\det(q_0(X_i, \mathrm{tag}_i, l))$ has exponent $\sum_i d(\mathrm{initial}_{\sigma(i)}, X_i) = \sum_j d(\mathrm{initial}_j, X_{\sigma^{-1}(j)}) \ge W([], X)$, giving the lower bound for all `tag`. For canonical `tag = id`, if $\sigma_0$ attains $W([], X)$, then each $\sigma \in S_k$ contributes the monomial $\prod_i X_{(X_i, i, \sigma(i))}$, whose middle index $i$ uniquely identifies $\sigma$; evaluating `MvPolynomial.coeff` at the multidegree of $\sigma_0$ gives $\mathrm{sign}(\sigma_0) \ne 0$, establishing exact valuation $W([], X)$.

### 4. Inductive Step $h \mapsto h \mathbin{+\!+} [r]$ (`step_sum_coeff_ne_zero`, `kserver_determinantal_rep`)

Given $(F, q)$ for $h$, adjoin fresh indeterminates $I = (M \times \mathrm{Fin}\ k) \oplus \mathrm{Fin}\ k$ by setting $F' = \mathrm{FractionRing}(\mathrm{MvPolynomial}\ I\ F)$, with canonical embedding $\iota : F \hookrightarrow F'$ and lifted vectors $\widetilde{q} = \mathrm{mapRingHom}\ \iota \circ q$. Form the generic combination
$$u_l = \sum_{s=0}^{k-1} b_s \cdot \widetilde{q}(r, s, l) \qquad (b_s = X_{\mathrm{inr}\ s}).$$
Since $\det(\widetilde{q}(r, i, l))$ has finite valuation $W(h, \mathrm{const}\ r) < \top$, the matrix is invertible and hence $u \ne 0$ (`exists_nonzero_lincomb`), giving a pivot row $l_0$ with $u_{l_0} \ne 0$. Defining $q'(x, \mathrm{tag}, \cdot)$ by the row-projection update with $\alpha(x, \mathrm{tag}) = a_{x, \mathrm{tag}} \cdot t^{d(x, r)}$ ($a_{x, \mathrm{tag}} = X_{\mathrm{inl}(x, \mathrm{tag})}$), `det_row_update_eq_sum_updateCol` yields
$$\det\bigl(q'(X_i, \mathrm{tag}_i, l)\bigr) = \sum_{j=0}^{k-1} \sum_{s=0}^{k-1} a_{X_j, \mathrm{tag}_j} b_s \, t^{d(X_j, r)} \cdot \mathrm{mapRingHom}\ \iota\!\left(\det\bigl(q((X[j \mapsto r])_i, (\mathrm{tag}[j \mapsto s])_i, l)\bigr)\right).$$
- **Lower bound:** By the induction hypothesis, each $(j, s)$-term has valuation at least $d(X_j, r) + W(h, X[j \mapsto r]) \ge W(h \mathbin{+\!+} [r], X)$.
- **Exactness for $\mathrm{tag} = \mathrm{id}$:** Choosing $j_0$ attaining $W(h \mathbin{+\!+} [r], X) = W(h, X[j_0 \mapsto r]) + d(X_{j_0}, r)$, the $(j_0, j_0)$-term has canonical tags $\mathrm{id}[j_0 \mapsto j_0] = \mathrm{id}$, hence nonzero leading coefficient in $F$, attached to the unique degree-2 monomial $X_{\mathrm{inl}(X_{j_0}, j_0)} X_{\mathrm{inr}\ j_0}$ (`step_sum_coeff_ne_zero`). Therefore the coefficient at $W(h \mathbin{+\!+} [r], X)$ is nonzero, closing the induction.

---

## Verification Metrics

| Metric | Value |
| :--- | :--- |
| **Target ID** | `wpc-k-server-conjecture.R1.H1` |
| **Upstream PR** | [#220592](https://github.com/lefttosolve2/open-math-agents/pull/220592) |
| **File Size** | `36.01 KiB` (`36,878` bytes, `711` lines) |
| **Isolated Compile Time** | `13.83 s` (`lean -j 4`, Lean `v4.33.1`, `0.99 GB` peak RSS) |
| **Errors / Warnings / `sorry`** | `0` / `0` / `0` |
| **Axioms (`#print axioms OMA.solution`)** | `[propext, Classical.choice, Quot.sound]` |
| **Linter (`tools/lint.py`)** | `{"ok": true, "errors": []}` |

---

## References

1. M. S. Manasse, L. A. McGeoch, and D. D. Sleator, *Competitive algorithms for server problems*, Journal of Algorithms **11** (1990), no. 2, 208–230. DOI: [10.1016/0196-6774(90)90003-W](https://doi.org/10.1016/0196-6774(90)90003-W).
2. E. Koutsoupias and C. H. Papadimitriou, *On the $k$-server conjecture*, Journal of the ACM **42** (1995), no. 5, 971–983. DOI: [10.1145/210118.210128](https://doi.org/10.1145/210118.210128).
3. C. Coester, E. Koutsoupias, and M. Zbysiński, *The $k$-server conjecture is true*, `arXiv:2609.15979` (September 2026), Theorem 2.4 and Lemmas 2.1–2.3.

---

*AI-Assistance Disclosure: This mathematical proof architecture, Lean 4 formalization, and technical exposition were developed with AI assistance and verified mechanically by the Lean 4 kernel (`v4.33.1`) against the upstream formal statement with zero `sorry`s and standard axioms only.*
