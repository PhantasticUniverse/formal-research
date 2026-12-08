# Nonexistence of a Monostable Homogeneous 9-Simplex (Lean 4 Formalization)

**Date:** 2026-12-08  
**Problem:** `monostable-homogeneous-simplex-dimension-nine` (Dawson 1985; Dawson–Finbow 2001)  
**Answer:** **No.** Every nondegenerate homogeneous $9$-simplex in $\mathbb{R}^9$ has at least two distinct stable facets; consequently, no monostable homogeneous $9$-simplex exists, and $d = 10$ is the sharp minimum dimension for homogeneous monostable simplices.

**Contribution & Prior Art:** Nonexistence of monostable homogeneous $9$-simplices already follows from **Papp, Regős, Domokos, and Bozóki (2023)** (`arXiv:2302.04252`, Corollary 6 and §2), where ordering the $10$ zero-sum barycentric gradients by decreasing norm yields their Eq. (1) (including boundary equality), and this $d = 9$ deduction is also explicitly stated in Zenodo `10.5281/zenodo.22997339` (2026-09-27 UTC; C. Zhao & M. Li). (An independent Lean argument was also reported in OMA `#226041`.) Methodologically, positive quadratic infeasibility certificates for equilibrium-count problems were pioneered by **Bozóki, Domokos, Kovács, and Regős (2022)** (*Int. J. Solids Struct.*, `arXiv:2103.12769`). This directory provides a **standalone, end-to-end Lean 4 kernel-verified proof** via a **rooted-tree reduction to all $719$ unlabeled rooted trees on $10$ vertices (`A000081(10)`)** and **exact-integer fraction-free Bareiss SPD certificates**—verified with zero `sorry`, zero `native_decide`, zero custom axioms, and clean `leanchecker` certification.

---

## 1. Background and Main Theorems

A nondegenerate $d$-simplex $\Delta = \mathrm{conv}\{v_0, \dots, v_d\} \subset \mathbb{R}^d$ of uniform density has centroid $G = \frac{1}{d+1} \sum_{i=0}^d v_i$. Its facet $F_i = \mathrm{conv}\{v_j : j \ne i\}$ is *stable* if the orthogonal projection of $G$ onto the affine hull $\mathrm{aff}(F_i)$ lies in the relative interior $\mathrm{relint}(F_i)$. A simplex is *monostable* (or *monostatic*) if exactly one of its $d+1$ facets is stable.

Dawson (1985) constructed a homogeneous monostable $10$-simplex by perturbing an exponential Conway double spiral (with an explicit numerical example later given by Domokos and Kovács, `arXiv:2103.13727`). On the nonexistence side, Conway and Guy settled $d = 3$, Dawson, Finbow, and Mak (1998) ruled out $d \le 7$, Dawson and Finbow (2001) proved nonexistence for all $d \le 8$, and Papp, Regős, Domokos, and Bozóki (2023, `arXiv:2302.04252`, Corollary 6) established nonexistence in $d = 9$.

We formalize both the nonexistence statement (`main`) and the stronger two-stable-facet theorem (`exists_two_stable_facets`) directly in Lean 4:

- **Theorem 1 (`main`):** *No monostable homogeneous $9$-simplex exists in $\mathbb{R}^9$.*
- **Theorem 2 (`exists_two_stable_facets`):** *Every nondegenerate homogeneous $9$-simplex in $\mathbb{R}^9$ has at least two distinct stable facets.*

---

## 2. Dual Barycentric Gradient Reduction

Let $v_0, \dots, v_d \in \mathbb{R}^d$ ($d \ge 2$) be affinely independent vertices of $\Delta$. Then $v_1 - v_0, \dots, v_d - v_0$ form a basis of $\mathbb{R}^d$. Let $w_1, \dots, w_d \in \mathbb{R}^d$ be the dual basis satisfying $\langle w_i, v_j - v_0 \rangle = \delta_{ij}$ for $1 \le i, j \le d$, and define $w_0 := -\sum_{i=1}^d w_i$. These vectors are the inward barycentric gradients (proportional to the inward facet area-normals) and satisfy:

1. $\sum_{i=0}^d w_i = 0$;
2. $\langle w_i, v_j - v_k \rangle = \delta_{ij} - \delta_{ik}$ for all $i, j, k \in \{0, \dots, d\}$;
3. $w_i \ne 0$ for all $i$, and $w_i \ne w_j$ for all $i \ne j$ (since $d \ge 2$).

For each facet $F_i$, define the barycentric weights
$$t_{ij} := \frac{1}{d+1} \left(1 - \frac{\langle w_i, w_j \rangle}{\|w_i\|^2}\right), \qquad j \in \{0, \dots, d\}.$$
Then $t_{ii} = 0$, $\sum_{j=0}^d t_{ij} = 1$, and $p_i := \sum_{j=0}^d t_{ij} v_j = G - \frac{1}{(d+1)\|w_i\|^2} w_i$. Because $\langle w_i, v_j - v_k \rangle = 0$ for all $j, k \ne i$, $p_i$ is the unique orthogonal projection of $G$ onto $\mathrm{aff}(F_i)$. By uniqueness of barycentric coordinates,

$$F_i \text{ is stable} \iff \forall j \ne i,\; t_{ij} > 0 \iff \forall j \ne i,\; \langle w_i, w_j \rangle < \|w_i\|^2.$$

Taking the contrapositive, if $F_i$ is unstable, there exists $p(i) \ne i$ such that $\langle w_i, w_{p(i)} \rangle \ge \|w_i\|^2$. By Cauchy–Schwarz, $\|w_i\|^2 \le \langle w_i, w_{p(i)} \rangle \le \|w_i\|\|w_{p(i)}\|$, so $\|w_i\| \le \|w_{p(i)}\|$; equality would force $\|w_i - w_{p(i)}\|^2 \le 0$ and hence $w_i = w_{p(i)}$, contradicting injectivity of $i \mapsto w_i$. Therefore:

$$\|w_i\| < \|w_{p(i)}\| \quad \text{strictly for every unstable facet } F_i.$$

In particular, any vertex $i^*$ maximizing $\|w_i\|$ cannot have a strict-norm-increasing instability witness, so $F_{i^*}$ is necessarily stable. Combined with `main` (which rules out a unique stable facet), every nondegenerate $9$-simplex must have at least two distinct stable facets (`exists_two_stable_facets`).

*(Connection to Papp–Regős–Domokos–Bozóki 2023: ordering the $10$ zero-sum barycentric gradients by decreasing norm gives their Eq. (1), including boundary equality, from which Corollary 6 already deduces nonexistence in $d = 9$.)*

---

## 3. Rooted-Tree Reduction and Exact Integer Bareiss Certificates

Suppose for contradiction that a $9$-simplex $\Delta \subset \mathbb{R}^9$ has at most one stable facet, say $F_r$ (so every $i \ne r$ is unstable). The parent map $i \mapsto p(i)$ ($i \ne r$) strictly increases the norm $\|w_i\|$, so it is acyclic and defines a spanning rooted tree $T$ on the $10$ vertices rooted at $r$. Relabeling the vertices in canonical DFS preorder with $0 \mapsto r$, $T$ is isomorphic to one of the $\text{A000081}(10) = 719$ unlabeled rooted trees on $10$ vertices, with parent array $(p_1, \dots, p_9) \in \{0, \dots, 9\}^9$ ($p_k < k$).

For any nonnegative weights $\alpha_1, \dots, \alpha_9 \ge 0$, consider the quadratic form on the $9$-dimensional hyperplane $\mathbf{1}^\perp = \{y \in \mathbb{R}^{10} : \sum_{i=0}^9 y_i = 0\}$:
$$Q_{T, \alpha}(y) := 2 \sum_{k=1}^9 \alpha_k \big(y_k^2 - y_k y_{p_k}\big).$$
Eliminating $y_0 = -\sum_{k=1}^9 y_k$ expresses $Q_{T, \alpha}(y) = x^\top M_{T,\alpha} x$ in terms of $x = (y_1, \dots, y_9) \in \mathbb{R}^9$, where $M_{T,\alpha} \in \mathbb{Z}^{9 \times 9}$ is the symmetric integer matrix with entries
$$(M_{T,\alpha})_{r,c} = 2\alpha_r \delta_{r,c} + \alpha_r \mathbf{1}_{p_r = 0} + \alpha_c \mathbf{1}_{p_c = 0} - \alpha_r \mathbf{1}_{p_r = c} - \alpha_c \mathbf{1}_{p_c = r} \qquad (1 \le r, c \le 9).$$

If $M_{T,\alpha}$ is strictly positive definite, then summing $Q_{T,\alpha}$ over the $9$ coordinates of $w_0, \dots, w_9 \in \mathbb{R}^9$ yields
$$0 < \sum_{m=1}^9 Q_{T,\alpha}\big(((w_{\sigma(0)})_m, \dots, (w_{\sigma(9)})_m)\big) = 2 \sum_{k=1}^9 \alpha_k \big(\|w_{\sigma(k)}\|^2 - \langle w_{\sigma(k)}, w_{\sigma(p_k)} \rangle\big) \le 0,$$
a contradiction (strict positivity holds because $w_{\sigma(1)} \ne 0$, so at least one coordinate vector is nonzero).

Candidate weight vectors $\alpha$ were discovered numerically via semidefinite programming (SDP) and rounded to small integers; **the proof itself is completely independent of the SDP solver** and relies solely on the resulting exact integer quadratic-form certificates:

- **In $d = 9$, all $719$ unlabeled rooted trees on $10$ vertices admit an exact integer certificate** $\alpha \in \{0, 1, \dots, 32\}^9$ whose $9 \times 9$ symmetric integer matrix $M_{T,\alpha}$ passes exact fraction-free Bareiss elimination with all $9$ leading principal minors strictly positive (e.g., the path tree $[0, 1, 2, 3, 4, 5, 6, 7, 8]$ is certified by $\alpha = [1, 5, 9, 11, 10, 9, 8, 6, 5]$). Across all $719$ certificates ($6{,}471$ leading minors, $58{,}239$ matrix entries), the largest Bareiss numerator is $301{,}494{,}742{,}336{,}982{,}863{,}616 \approx 3.01 \times 10^{20}$ (with individual pre-subtraction products reaching $\approx 5.21 \times 10^{20}$).
- **Comparison with $d = 10$:** In dimension $10$ ($11$ vertices), the path tree ($p_k = k - 1$) is still **infeasible**—consistent with Dawson and Finbow (2001)—with exact integer obstruction $\alpha = [7, 32, 61, 78, 82, 76, 64, 50, 33, 17]$, whose $10$ leading principal minors are all strictly positive, ending at $\det M = 49{,}861{,}383{,}767{,}600$. By contrast, the **double-spiral tree** (two $5$-edge branches sharing a root) is feasible in $d = 10$, matching the Conway double-spiral construction of Dawson (1985) and Domokos–Kovács (2021).

---

## 4. Machine-Checked Lean 4 Formalization (`lean/`)

The entire proof—from the affine-independence definition of a $9$-simplex in `EuclideanSpace ℝ (Fin 9)` and orthogonal projection of the centroid, through dual barycentric gradients, strict-norm rooted-tree canonicalization into the $719$ trees of `allCanonTrees 10`, exact-integer Bareiss Schur-complement soundness, kernel-checked `decide` verification of all $719$ certificates, and the two-stable-facet strengthening—is formalized as a standalone Lean 4 Lake project in [`lean/`](lean/):

- **Toolchain:** `leanprover/lean4:v4.33.1`
- **Pinned Mathlib commit:** `0df444a360eaa60ab8c11dca51a86af692955474`
- **Modules:** [`lean/Monostable9Simplex/Proof.lean`](lean/Monostable9Simplex/Proof.lean) (`2,647` lines) and [`lean/Monostable9Simplex.lean`](lean/Monostable9Simplex.lean) (root module with `#print axioms`)
- **Zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom `axiom`s**, **zero warnings**.
- **Minimal targeted `Mathlib.*` imports** (no bare `import Mathlib`), reducing transitive Lake jobs from `8,690` to `2,385` and keeping `leanchecker` peak RSS at `~4.1 GB`.
- **Kernel axiom audit (`#print axioms`):**
  ```text
  'OMA.Physics.monostable_homogeneous_simplex_dimension_nine.main' depends on axioms: [propext, Classical.choice, Quot.sound]
  'OMA.Physics.monostable_homogeneous_simplex_dimension_nine.exists_two_stable_facets' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

### Reproduce Locally

```bash
cd physics/monostable-homogeneous-simplex-dimension-nine/lean
lake exe cache get
lake build Monostable9Simplex
lake env leanchecker Monostable9Simplex.Proof
lake env leanchecker Monostable9Simplex
```

---

## 5. References

1. R. J. MacG. Dawson, *Monostatic simplexes*, Amer. Math. Monthly **92** (1985), 541–546.
2. R. J. MacG. Dawson, W. Finbow, and P. Mak, *Monostatic simplexes II*, Geom. Dedicata **70** (1998), 209–219.
3. R. J. MacG. Dawson and W. Finbow, *Monostatic simplexes III*, Geom. Dedicata **84** (2001), 101–113.
4. G. Domokos and F. Kovács, *Conway's spiral and a discrete Gömböc with 21 point masses*, `arXiv:2103.13727` (2021).
5. S. Bozóki, G. Domokos, F. Kovács, and K. Regős, *Mono-unstable polyhedra with point masses have at least 8 vertices*, Int. J. Solids Struct. **234–235** (2022), 111276, `arXiv:2103.12769`.
6. D. Papp, K. Regős, G. Domokos, and S. Bozóki, *The smallest mono-unstable convex polyhedron with point masses has 8 faces and 11 vertices*, Corollary 6 & §2, `arXiv:2302.04252` (2023).
7. C. Zhao and M. Li, *The Minimum Dimension of a Homogeneous Monostable Simplex Is Ten*, Zenodo `10.5281/zenodo.22997339` (2026-09-27 UTC).
8. OEIS Foundation Inc., *Entry A000081 (Number of unlabeled rooted trees with $n$ nodes)*, `https://oeis.org/A000081` ($a(10) = 719$).

---

*AI-Assistance Disclosure: The SDP candidate-weight search, exact-integer Bareiss certificate generation, Lean 4 formalization, and technical exposition were developed with AI assistance and independently verified end-to-end by the Lean 4 kernel (`v4.33.1`) and `leanchecker`.*
