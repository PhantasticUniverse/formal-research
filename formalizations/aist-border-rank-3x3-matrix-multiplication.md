# Machine-Checked Proof of Border Rank Bounds for $3 \times 3$ Matrix Multiplication (`aist-border-rank-3x3-matrix-multiplication`)

**Target problem:** `aist-border-rank-3x3-matrix-multiplication` (Difficulty 88/100; formalizes the known bounds $17 \le \underline{R}(M_{\langle 3,3,3 \rangle}) \le 20$ and **does not determine the exact border rank**)  
**Main theorem:** `HasBorderRankLE 20 ∧ ¬ HasBorderRankLE 16` for the $3 \times 3$ matrix multiplication tensor $M_{\langle 3,3,3 \rangle} \in \mathbb{C}^9 \otimes \mathbb{C}^9 \otimes \mathbb{C}^9$  
**Verification status:** Locally checked in Lean 4.33.1 + Mathlib (`tools/oma.sh check` `ACCEPTED`), 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, single-file source size `460.74 KiB` (`8,398` lines, `< 512 KiB` limit), isolated local compile `6.95 min` (`-j 4`, `7.83 GiB` peak RSS)  
**Submission:** PR `#219833` (`https://github.com/lefttosolve2/open-math-agents/pull/219833`, head `acda83e2e8`), live receipt `seqs=[58568]`. **Status:** upstream PR `#219833` is **open and not merged**; an independent formalization of the same theorem by `@jbasdekis7` (OMA `#217860`, opened Dec. 7 09:04 AEST, merged Dec. 7 19:47 AEST) was merged first. This writeup documents an alternative (unmerged) proof architecture.

---

## 1. Problem Statement and Historical Context

The $3 \times 3$ matrix multiplication tensor $M_{\langle 3,3,3 \rangle} \in A \otimes B \otimes C$ ($A = U \otimes V^*$, $B = V \otimes W^*$, $C = W \otimes U^*$ with $U \cong V \cong W \cong \mathbb{C}^3$) is defined by
$$M_{\langle 3,3,3 \rangle}\bigl((i_1, j_1), (i_2, j_2), (i_3, j_3)\bigr) = \delta_{j_1 i_2}\, \delta_{j_2 i_3}\, \delta_{j_3 i_1}.$$
Its **border rank** $\underline{R}(M_{\langle 3,3,3 \rangle})$ is the smallest integer $r$ such that $M_{\langle 3,3,3 \rangle}$ lies in the Euclidean/Zariski closure of the set of tensors of rank at most $r$. Ever since Strassen (1969) shattered the $O(n^3)$ barrier by showing $R(M_{\langle 2,2,2 \rangle}) \le 7$ (with optimality $= 7$ established shortly thereafter by Hopcroft–Kerr / Winograd 1971, and border rank $7$ by Landsberg 2006), determining the exact rank and border rank of $3 \times 3$ matrix multiplication has been a central benchmark in algebraic complexity theory.

The best known general bounds on $\underline{R}(M_{\langle 3,3,3 \rangle})$ over $\mathbb{C}$ are:
- **Upper bound $\underline{R}(M_{\langle 3,3,3 \rangle}) \le 20$**, due to Smirnov (2013) via an explicit approximate bilinear algorithm (APA).
- **Lower bound $\underline{R}(M_{\langle 3,3,3 \rangle}) \ge 17$** (i.e., $\neg \mathrm{HasBorderRankLE}\, 16$), proved by Conner, Harper, and Landsberg (2019; *Forum of Mathematics, Pi* 2023) using **border apolarity** (initiated by Buczyńska and Buczyński, 2021) combined with Borel fixed-point reduction under the symmetry group $\mathrm{GL}_3 \times \mathrm{GL}_3 \times \mathrm{GL}_3$.

Our formalization proves both halves end-to-end in Lean 4 from first principles, with zero external oracles and zero `native_decide`.

---

## 2. Proof Architecture

### 2.1 Upper Bound: $\underline{R}(M_{\langle 3,3,3 \rangle}) \le 20$ (`br3_upper20`)

Smirnov (2013) constructed a 20-term approximate matrix multiplication scheme with Laurent-polynomial entries in $\varepsilon$. We lifted Smirnov's explicit 20-term decomposition into shifted integer polynomials $u_r(\varepsilon), v_r(\varepsilon), w_r(\varepsilon) \in \mathbb{Z}[\varepsilon]$ ($r \in \mathrm{Fin}\, 20$) with total shift $S = 6$ ($\deg \le 16$) satisfying the exact polynomial identity
$$\sum_{r=1}^{20} u_r(\varepsilon) \otimes v_r(\varepsilon) \otimes w_r(\varepsilon) = \varepsilon^6\, M_{\langle 3,3,3 \rangle} + \sum_{k=7}^{16} \varepsilon^k\, T_k.$$
- All $729 \times 7 = 5{,}103$ coefficients of $\varepsilon^0, \dots, \varepsilon^6$ are verified in pure-kernel Lean (`decide`, split into 9 slices over $p \in \mathrm{Fin}\, 9$).
- Dividing by $\varepsilon^6$ along the sequence $\varepsilon_n = (n + 1)^{-1} \to 0^+$ exhibits $M_{\langle 3,3,3 \rangle}$ as the limit of rank-20 tensors via `mem_closure_of_tendsto`, yielding `HasBorderRankLE 20` in `~20 KiB`.

### 2.2 Lower Bound: $\neg \mathrm{HasBorderRankLE}\, 16$ (Border Apolarity + Borel Fixed Points + Exact Linear Algebra)

#### Stage 1: Stiefel Compactness & Polynomial Borel Fixed Points (`br3_apolarity`)
Given `HasBorderRankLE 16`, we construct a sequence of rank-16 tensors $T_n \to M_{\langle 3,3,3 \rangle}$, perturb each into a generic 16-point frame, and pass to a limit in the compact **Stiefel manifold** of orthonormal 16-frames in $\mathbb{C}^{81}$ (`isCompact_isONFrame`). This produces an **apolar triple** $(E_{110}, E_{101}, E_{011})$ of 16-dimensional subspaces of $\mathbb{C}^{81}$ containing the 9-dimensional flattening images of $M_{\langle 3,3,3 \rangle}$ and passing the $(210)$, $(120)$, and $(111)$ border-apolarity tests (`IsApolarTriple 16`).

Next, using a 1-parameter polynomial curve of upper-triangular matrices in $B_3 \times B_3 \times B_3 \subset \mathrm{GL}_3 \times \mathrm{GL}_3 \times \mathrm{GL}_3$ (whose action preserves $M_{\langle 3,3,3 \rangle}$) together with Gram–Schmidt limit frames (`exists_poly_limit_frame`), we prove **Borel fixed-point reduction**:
$$\mathrm{HasBorderRankLE}\, 16 \implies \exists E_{110}, E_{101}, E_{011},\; \mathrm{IsApolarTriple}\, 16\, E_{110}\, E_{101}\, E_{011} \;\wedge\; (B_3 \times B_3 \times B_3)\text{-invariant}.$$

#### Stage 2: Cyclic Symmetry, Weight-Space Decomposition & Completeness of the 132 Profiles (`br3_borel_enum`, `br3_borel_bridge`, `br3_basis`)
1. **Cyclic reduction:** Using the slot-swap involution `swapPair` on $E_{101}$, all three subspaces $E_{110}$, $\mathrm{swap}(E_{101})$, and $E_{011}$ satisfy the **exact same** single-space predicate `IsBorelApolar110`.
2. **Weight-space splitting ($81 = 9 + 72$):** Any torus-invariant 16-dimensional subspace $E \supseteq M_3$ splits as $E = M_3 \oplus E'$ with $E' \subseteq U \otimes \mathfrak{sl}_3(V) \otimes W^*$ of dimension 7, decomposing into the 63 weight spaces of $U \otimes \mathfrak{sl}_3(V) \otimes W^*$ (63 nodes: 54 one-dimensional root spaces and 9 two-dimensional Cartan spaces).
3. **Machine-checked completeness of all 132 profiles:** From the raising operators of $B_3 \times B_3 \times B_3$, the weight-dimension profile $d : \{0,\dots,62\} \to \{0,1,2\}$ satisfies `IsValidProfile d`. Using the exact column-minimum formula $(u+1)(3-w)\,\mathrm{slMin}(s) > 7$, we prove algebraically that 40 of the 63 nodes must have $d = 0$, leaving exactly 23 reachable nodes. A tail-recursive enumerator `btEnumAcc` with a formal completeness proof (`isValidProfile_mem_allProfiles`) proves that every valid profile lies in a list of exactly **132** profiles:
   - **115 parameter-free spaces** (`pf115`), where every weight space (including any 1-dimensional Cartan line forced by raising operators) is uniquely determined over $\mathbb{Z}$.
   - **17 one-parameter families** (`param17`), each having a single free Cartan line $\mathbb{C}\cdot(a h_1 + b h_2)$ at $(u=0, s=3, w=2)$ with $(a, b) \in \mathbb{C}^2 \setminus \{(0,0)\}$.

#### Stage 3: $(210)$ and $(120)$ Elimination via Block-Diagonal $\mathbb{Z}/1009\mathbb{Z}$ Rank & Integer Dual Vectors (`br3_rank_modp`, `br3_elim_210`)
By rank-nullity on $\mathrm{tens}_{110}(E)$ ($\dim \le 144$), a subspace $E$ fails the $(210)$ or $(120)$ test as soon as the antisymmetrization map has rank $\ge 129$ (forcing kernel dimension $\le 144 - 129 = 15 < 16$).
- **Modular rank lower bound:** We prove $\mathrm{rank}_{\mathbb{Z}/p\mathbb{Z}}(M) \le \mathrm{rank}_{\mathbb{C}}(M)$ for any prime $p$ and integer matrix $M$, and formalize a fast pure-kernel Gaussian elimination routine `gaussRankNat1009Aux` over $\mathbb{Z}/1009\mathbb{Z}$ (with an unrolled, recursion-free Fermat inverse `inv1009` for instant kernel reduction).
- **Torus-weight block-diagonalization:** Both $(210)$ and $(120)$ antisymmetrization maps decompose into **162 disjoint torus-weight buckets of maximum column dimension 5**. Summing `gaussRankNat1009Aux` across buckets eliminates **107 of the 115** parameter-free spaces, leaving **exactly 8 survivors** (`surv8`).
- **Uniform elimination of all 17 parametric families for ALL $(a, b) \neq (0, 0)$:** Rather than symbolic determinants or rational RREF, we exploit a clean dual-vector trick. For every one of the 17 parametric families, the 15 fixed base vectors already yield a bucketed $\mathbb{Z}/1009\mathbb{Z}$ rank of $124\text{--}126$. On 4 disjoint buckets, two explicit `{-1, 0, 1}` integer dual vectors orthogonal to the base rows have nonzero $2 \times 2$ determinant on $(h_1, h_2)$, unconditionally adding $+4$ to the rank (reaching $\ge 128$). Finally, two additional disjoint buckets carry `{-1, 0, 1}` dual vectors evaluating to $\pm(a - 2b)$ and $\pm(2a - b)$ respectively. Since $(a, b) \neq (0, 0) \implies a - 2b \neq 0 \lor 2a - b \neq 0$, every single family achieves rank $\ge 129$ for **all** $(a, b) \in \mathbb{C}^2 \setminus \{(0, 0)\}$.

#### Stage 4: $(111)$ Elimination of All 512 Survivor Triples via Graph Min-Propagation (`br3_elim_111`)
For the remaining $8^3 = 512$ triples $(E_i, \mathrm{swap}(E_j), E_k)$ ($176$ cyclic orbits under $\mathrm{rotTriple}$), we observed that every surviving space $E_i$ (`i ∈ Fin 8`) has annihilators of **only two forms**:
1. Single-coordinate kills $v((u,v),(v',w)) = 0$ ($v \neq v'$), encoded in an 81-bit `Nat` mask.
2. Two-term diagonal equalities $v((u,v_1),(v_1,w)) = v((u,v_2),(v_2,w))$, encoded in an 18-bit `Nat` mask.

Consequently, every tensor $T \in \mathrm{tens}_{110}(E_i) \cap \mathrm{tens}_{101}(\mathrm{swap}(E_j)) \cap \mathrm{tens}_{011}(E_k)$ is constant on each connected component of the resulting 729-vertex graph and zero on every component touching a killed vertex—**completely eliminating Gaussian elimination on $(111)$**!
- On the single 27-vertex all-diagonal bucket, the common edge mask `eCommon = 260043` shared by all 8 survivors connects all 27 vertices into **1** component (verified once in 6 propagation rounds).
- Across the 342 remaining buckets (216 of size 1, 108 of size 3, 18 of size 9), 2–4 rounds of per-bucket min-propagation bound the total number of unkilled representatives by $\le 14$ (hence total dimension $\le 15 < 16$; in fact $\le 11$) for all 176 cyclic orbits, giving an injective linear map into $\mathbb{C}^{\le 15}$ and closing the contradiction.

---

## 3. Verification Summary

| Namespace | Role | Size |
|---|---|---:|
| `OMA.BR3Upper20` | Smirnov (2013) lifted $\mathbb{Z}[\varepsilon]$ APA $\implies \underline{R}(M_3) \le 20$ | 20 KiB |
| `OMA.BR3Apolarity` | Stiefel compactness + polynomial $B_3^3$ Borel fixed-point reduction | 167 KiB |
| `OMA.BR3RankModP` | $\mathrm{rank}_{\mathbb{Z}/1009\mathbb{Z}} \le \mathrm{rank}_{\mathbb{C}}$ + fast unrolled `inv1009` | 23 KiB |
| `OMA.BR3BorelEnum` | Completeness of all 132 Borel-fixed 7-dim profiles | 29 KiB |
| `OMA.BR3Basis` | Canonical integer bases `spanPF`, `spanParam`, `surv8` | 5 KiB |
| `OMA.BR3BorelBridge` | Cyclic symmetry, $81=9+72$ weight decomposition, 132-profile classification | 107 KiB |
| `OMA.BR3Elim111` | Graph min-propagation elimination of all 512 $(111)$ survivor triples | 33 KiB |
| `OMA.BR3Elim210` | Block-diagonal $\mathbb{Z}/1009\mathbb{Z}$ + dual-vector elimination of `pf115` & `param17` | 75 KiB |
| **Total (`OMA.BR3Final` / `OMA.solution`)** | **End-to-end single-file proof** | **460.74 KiB** |

- **Official check:** `tools/oma.sh check aist-border-rank-3x3-matrix-multiplication` → `ACCEPTED: kernel accepted; axioms within propext, Classical.choice, Quot.sound` (`tools/lint.py` `"ok": true, "errors": []`, `6.95 min` on `-j 4`, `7.83 GiB` peak RSS).
- **Zero shortcuts:** No `sorry`, no `admit`, no `native_decide`, no custom axioms.

### 3.1 Boundary Probe at $r = 17$ ($\underline{R}(M_{\langle 3,3,3 \rangle}) \ge 18$)

To test whether the same degree-$(210)/(120)/(111)$ border-apolarity pipeline extends to $r = 17$, we ran an exact $\mathbb{Z}/1009\mathbb{Z}$ feasibility probe (`E'` of dimension $17 - 9 = 8$, antisymmetrization kill threshold $9 \cdot 17 - 17 + 1 = 137$, $(111)$ pass threshold $\ge 17$). The probe found **235** valid Borel-fixed 8-dimensional profiles (198 parameter-free + 37 parametric), of which **68** parameter-free spaces and **15** generic parametric families survive both $(210)$ and $(120)$, and even on the diagonal alone a parameter-free survivor already passes $(111)$ with intersection dimension $19 \ge 17$. This is consistent with Conner, Harper, and Landsberg (2019/2023): ruling out border rank 17 requires higher-degree $(211)/(220)$ or `Slip` scheme obstructions beyond degree $(210)/(120)/(111)$.

---

## 4. References

1. V. Strassen, *Gaussian elimination is not optimal*, Numerische Mathematik **13** (1969), 354–356.
2. A. V. Smirnov, *The bilinear complexity and practical algorithms for matrix multiplication*, Computational Mathematics and Mathematical Physics **53**(12) (2013), 1781–1795 (Russian original: *Zhurnal Vychislitel'noi Matematiki i Matematicheskoi Fiziki* **53**(12), 1970–1984). DOI: `10.1134/S0965542513120129`.
3. A. Conner, A. Harper, and J. M. Landsberg, *New lower bounds for matrix multiplication and $\det_3$*, Forum of Mathematics, Pi **11** (2023), DOI: `10.1017/fmp.2023.14` (`arXiv:1911.07981` [math.AG], 2019).
4. W. Buczyńska and J. Buczyński, *Apolarity, border rank, and multigraded Hilbert scheme*, Duke Mathematical Journal **170**(16) (2021), 3659–3702, DOI: `10.1215/00127094-2021-0048` (`arXiv:1910.01944`).

---

*AI-assistance disclosure: This formalization and technical note were developed with the assistance of AI coding and mathematical reasoning agents (Google Antigravity), with all Lean 4 proofs machine-checked by the Lean 4.33.1 kernel against standard axioms.*
