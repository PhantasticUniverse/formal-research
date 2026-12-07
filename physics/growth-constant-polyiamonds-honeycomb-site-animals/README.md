# Certified Enclosure for the Growth Constant of Polyiamonds ($\lambda_T$)

**Date:** 2026-12-07  
**Problem:** `growth-constant-polyiamonds-honeycomb-site-animals` (Left to Solve Physics Track; [PR #219693](https://github.com/lefttosolve2/open-math-agents/pull/219693))  
**Certified Enclosure:**

$$\frac{7427}{2500} \le \lambda_T \le \frac{16117}{5000} \qquad (2.9708 \le \lambda_T \le 3.2234)$$

---

## 1. Problem Statement and Baselines

A fixed $n$-polyiamond is a connected set of $n$ unit triangles of the regular triangular tiling of the plane counted up to translation (equivalently, a site animal of the dual honeycomb lattice $\mathbb{H}$, OEIS A001420: $T(1)=2, T(2)=3, T(3)=6, T(4)=14, T(5)=36, T(6)=94, T(7)=250, T(8)=675, \ldots$). The exponential growth constant

$$\lambda_T = \lim_{n \to \infty} T(n)^{1/n} = \sup_{n \ge 1} T(n)^{1/n}$$

exists by Klarner's theorem and Bui's (2023) supermultiplicativity theorem $T(\ell + m) \ge T(\ell)T(m)$ for $(\ell, m) \ne (1, 1)$. Numerically, $\lambda_T$ is estimated near $3.04 \pm 0.02$ (Barequet, Shalah, and Zheng 2019), but its exact value remains open.

| Source | Lower Bound | Upper Bound | Interval Width | Method |
| --- | :---: | :---: | :---: | --- |
| Barequet–Shalah–Zheng (2019) / Barequet–Rote–Shalah (2019) | $2.8424$ | $3.6108$ | $0.7684$ | Concatenation + $T(75)$ decomposition |
| Bui (2023) / Bui (2025, arXiv:2510.06806) | $2.8578$ | $3.6107186\ldots$ | $0.7529$ | $T(75)^{1/75}$ / 3-state recurrence |
| **This work (`PhantasticUniverse-1`)** | **$7427/2500 = 2.9708$** | **$16117/5000 = 3.2234$** | **$0.2526$** | **$W=25$ compressed twisted cylinder + 988-pattern Bellman convolutional recurrence** |

This result narrows the published certified interval by a factor of **$2.98\times$**, advancing the lower bound by **$+0.1130$** over Bui (2023) and lowering the upper bound by **$-0.3873$** below Bui (2025) and Barequet–Rote–Shalah (2019).

---

## 2. Lower Bound: Compressed-Frontier Honeycomb Twisted Cylinder ($W = 25$)

### Covering-map lift ($Z_W(n) \le T(n)$)
Represent the honeycomb lattice $\mathbb{H}$ in brickwall coordinates $(c, r) \in \mathbb{Z}^2$ with vertical edges $(c, r) \sim (c, r+1)$ and horizontal edges $(c, r) \sim (c+1, r)$ whenever $c + r$ is even. For any odd $W \ge 3$, the shift $(1, W)$ preserves $(c + r) \bmod 2$ and is a Bravais lattice translation of $\mathbb{H}$. Quotienting by $\langle (1, W) \rangle$ yields the honeycomb twisted cylinder $\mathcal{H}_W$ with covering map $\pi(c, r) = r - Wc \in \mathbb{Z}$. In this 1D indexing, every vertex $k \in \mathbb{Z}$ has edges $k \sim k+1$ (for all $k$) and $k \sim k - W$ (for even $k$; equivalently $k \sim k + W$ for odd $k$).

By Barequet–Moffie–Ribó–Rote (2006, Lemma 1), every fixed $n$-polyiamond $Y \subset \mathcal{H}_W$ (counted up to even shifts $k \mapsto k+2$, which lift to Bravais translations of $\mathbb{H}$) has a spanning tree $T$ of $G(Y)$ that lifts uniquely (up to translation) to a tree $\tilde{T} \subset \mathbb{H}$. Its vertex set $\beta(Y) = V(\tilde{T})$ is a planar $n$-polyiamond with $\pi(\beta(Y)) = Y$, making $\beta$ injective and proving $Z_W(n) \le T(n)$ for all $n \ge 1$ and hence $\lambda_W \le \lambda_T$.

### Compressed 2-step frontier ($m = (W+1)/2$)
Before deciding an even site $k$, every even site in $\{k - W, \dots, k - 2\}$ already has all three of its neighbors decided and cannot connect to any future site. Only the $m = (W + 1)/2$ odd sites $\{k - W, k - W + 2, \dots, k - 1\}$ remain active. Composing two consecutive site decisions (even $k$, then odd $k + 1$) eliminates the parity phase and yields a single 2-step transfer operator

$$M(x) = T_{00} + x(T_{01} + T_{10}) + x^2 T_{11}$$

on canonical non-crossing connectivity partitions of length $m$. Because $m = (W+1)/2$ halves the frontier width relative to the square lattice, $W = 25$ ($m = 13$) has only $|S| = 5{,}351{,}932$ reachable non-empty states starting from the single-occupied state $s_0 = (0, \dots, 0, 1)$, fitting in $< 1\text{ GB}$ RAM.

### Bit-exact 2-limb integer Collatz–Wielandt verification
At $P_L / Q_L = 7427 / 2500 = 2.9708$ ($x = Q_L / P_L$), an untrusted float64 power iteration generates a candidate positive vector, which is quantized to strictly positive integers $v \in \mathbb{Z}_{>0}^{|S|}$ (`SCALE` $= 2^{50}$) and verified in bit-exact 2-limb base-$2^{26}$ `int64` arithmetic (with an explicit overflow guard $(P_L + Q_L)^2 \cdot 2^{26} < 2^{62}$) to satisfy

$$P_L^2 (T_{00} v) + P_L Q_L (T_{01} v + T_{10} v) + Q_L^2 (T_{11} v) \ge P_L^2 v.$$

Inductively $M(x)^k v \ge v$ for all $k \ge 1$. Appending a closing block of $W$ occupied sites $\{2k, \dots, 2k+W-1\}$ to any length-$k$ path from the single-occupied seed state $s_0$ (which itself contributes an initial factor of $x$) merges all active frontier components into a single connected polyiamond on $\mathcal{H}_W$ of unique span $2k + W$, so different $k$ and different paths yield distinct polyiamonds. Thus $\sum_{n \ge 1} Z_{25}(n) x^n \ge x^{W+1} \sum_{k \ge 1} v_{s_0} / \max_j v_j = +\infty$, proving $\lambda_T \ge \lambda_{25} \ge 7427/2500$.

*Lower-bound verification scope:* `run.py` mechanically certifies the exact 2-limb integer Collatz–Wielandt inequality on the `5,351,932`-state compressed twisted-cylinder transfer matrix $M(x)$; the covering-map lift $Z_W(n) \le T(n)$ (Barequet–Moffie–Ribó–Rote, 2006, Lemma 1), the 2-step frontier compression correctness, and the closing-block divergence argument are proved analytically above rather than inside `run.py`.

---

## 3. Upper Bound: Sensitivity-Guided Bellman Convolutional Recurrence (988 Patterns)

### Symmetric coordinates and half-plane root coverage
Embed $\mathbb{H}$ in $\mathbb{Z}^3$ via $(a, b, c)$ with $a + b + c \in \{0, 1\}$, where sublattice-0 vertices have neighbors $(a+1,b,c), (a,b+1,c), (a,b,c+1)$ and sublattice-1 vertices have $(a-1,b,c), (a,b-1,c), (a,b,c-1)$. The full automorphism group fixing the origin is $D_3$ (all 6 coordinate permutations), combined with sublattice-swapping inversion $p \mapsto v - p$. Every finite polyiamond $P$ has a unique vertex minimizing $L(a, b, c) = (b - c, 2a - b - c)$; depending on the sublattice of this minimum, $(P, c)$ matches one of two half-plane root patterns $S_0, S_1$, giving $T(n) \le f_0(n) + f_1(n)$.

### Exact combinatorial rules and Bellman discovery
Each pattern $S_i = (O_i, F_i)$ counts occurrences of a connected required-occupied cluster $O_i$ and a disjoint forbidden set $F_i$. Extending Bui (2025, arXiv:2510.06806 and arXiv:2511.00461) to multi-cell patterns, we apply five exact rules:

1. **Dead:** $N(O) \subseteq O \cup F \implies \Phi_i(x) \le x^{|O|}$.
2. **Peel:** $c \in O$ with $N(c) \subseteq O \cup F$ and $O \setminus \{c\}$ connected $\implies \Phi_i(x) \le x \Phi_j(x)$ for a $D_6$-relaxation of $(O \setminus \{c\}, F \cup \{c\})$.
3. **Split:** $u \in N(O) \setminus (O \cup F) \implies \Phi_i(x) \le \Phi_{j_1}(x) + \Phi_{j_2}(x)$ for relaxations of $(O, F \cup \{u\})$ and $(O \cup \{u\}, F)$.
4. **Cut-vertex (`cut5b`):** $c \in O$ with $N(c) \subseteq O \cup F$ and $O \setminus \{c\} = O_1 \sqcup O_2$ (two non-adjacent connected components) $\implies \Phi_i(x) \le x \Phi_{j_1}(x) \Phi_{j_2}(x)$. *Convolutional partition lemma:* given any polyiamond $P$ matching $(O, F)$, choose a spanning tree $\mathcal{T}$ of $P$ containing a spanning tree of $O_1$, a spanning tree of $O_2$, and the unique edges from $c$ to $O_1$ and $O_2$ (which exist because $c$ is a cut-vertex of $O$ with $N(c) \subseteq O \cup F$). Deleting $c$ splits $\mathcal{T}$ into two vertex-disjoint trees $\mathcal{T}_1 \ni O_1$ and $\mathcal{T}_2 \ni O_2$ whose vertex sets $P_1, P_2$ partition $P \setminus \{c\}$ into two connected polyiamonds with $|P_1| + |P_2| = |P| - 1$. Every prescribed boundary vertex in $N(O_1) \setminus N(O_2)$ (resp. $N(O_2) \setminus N(O_1)$) that lies in $F$ remains forbidden in $P_1$ (resp. $P_2$), while any shared forbidden vertex in $F \cap N(O_1) \cap N(O_2)$ is allocated to one side according to the rule witness; moreover $c$ itself is forbidden in both $P_1$ and $P_2$. Thus $(P_1, P_2)$ maps injectively into the product of the two relaxed pattern classes, giving $\Phi_i(x) \le x \Phi_{j_1}(x) \Phi_{j_2}(x)$.
5. **Bipartition (`cut5a`):** $O = O_1 \sqcup O_2$ (two disjoint nonempty connected subclusters of $O$) $\implies \Phi_i(x) \le \Phi_{j_1}(x) \Phi_{j_2}(x)$ by the same spanning-tree partition argument: extend spanning trees of $O_1$ and $O_2$ to a spanning forest of $P$ with two components $P_1 \supseteq O_1$ and $P_2 \supseteq O_2$ partitioning $P$, allocating prescribed forbidden vertices to their respective sides. Since $O_1, O_2 \ne \emptyset$, every convolution term satisfies $1 \le |P_1|, |P_2| \le |P| - 1$, ensuring strict size decrease in the induction.

Offline discovery used sensitivity-guided Bellman policy iteration paired with sparse Newton solves (`scipy.sparse.linalg.spsolve`) to expand the highest-sensitivity `cut` states (ranked by left Perron sensitivity $w_i v_i$) up to $|O| \le 8$ and forbidden radius $3$, yielding a closed 988-pattern policy with critical point $\lambda_c \approx 3.2233825$.

### Zero-trust exact integer verification
The 988-pattern certificate (20.5 KB compressed) is verified from scratch in `run.py`:
- Half-plane relaxation of root patterns $0$ and $1$.
- Connectivity, valid coordinates, and $O_i \cap F_i = \emptyset$ for all 988 patterns.
- Independent verification of every rule witness (`dead`, `peel`, `split`, `cut5b`, `cut5a`) against the honeycomb lattice.
- Acyclicity of the `split` subgraph via Kahn topological sort (establishing strong induction on $(n, \text{topo\_rank})$).
- Exact Python `int` verification of all 988 supersolution inequalities at $P_U / Q_U = 16117 / 5000 = 3.2234$ (explicitly asserting $D > 0$, with $D = 10^{12}$).

---

## 4. Verification Summary

- **Standalone execution (`python3 -I run.py`):** Outputs `{"interval": ["7427/2500", "16117/5000"]}` in `73.51 s` wall time (`60.91 s` user, `9.80 s` sys; `965,181,440` bytes ≈ `920.5 MiB` peak RSS via `/usr/bin/time -l`, `run.py` size `35,586 B`).
- **Official checker (`physics_evidence_check.py`):** `0` errors.
- **Blind fault-injection:**
  - Tightening $P_U$ by $-1$ to $16116/5000 = 3.2232$ fails immediately (`Dead inequality failed at 5`).
  - Corrupting the half-plane root check fails immediately (`Root pattern 0 fails half-plane check`).
  - Tightening $P_L$ by $+1$ to $7428/2500 = 2.9712$ fails the exact 2-limb integer Collatz–Wielandt check.
- **Sanity check against OEIS A001420:** Direct enumeration confirms $Z_3(1..7) = [2,3,6,11,20,37,68]$, $Z_5(1..7) = [2,3,6,14,36,89,214]$, and $Z_7(1..7) = [2,3,6,14,36,94,250]$, all $\le T(1..7) = [2,3,6,14,36,94,250]$.

---

## 5. AI-Assistance Disclosure

This certified enclosure, its offline Bellman/transfer-matrix discovery scripts, its standalone zero-trust verifier `run.py`, and this technical note were developed with AI assistance. All mathematical bounds are independently certified by deterministic exact integer arithmetic inside `run.py` with zero reliance on floating-point approximations or unverified heuristics.

---

## References

1. D. A. Klarner, "Cell growth problems," *Canadian Journal of Mathematics*, vol. 19, pp. 851–863, 1967 (DOI: `10.4153/CJM-1967-080-4`).
2. OEIS Foundation Inc., "Sequence A001420: Number of fixed triangular-celled animals (polyiamonds) with $n$ cells," *The On-Line Encyclopedia of Integer Sequences*, https://oeis.org/A001420.
3. G. Barequet, M. Moffie, A. Ribó, and G. Rote, "Counting polyominoes on twisted cylinders," *Integers*, vol. 6, #A22, 2006 (conference version in *DMTCS Proceedings*, vol. AE, pp. 369–374, 2005; DOI: `10.46298/dmtcs.3446`).
4. G. Barequet, M. Shalah, and Y. Zheng, "An improved lower bound on the growth constant of polyiamonds," *Journal of Combinatorial Optimization*, vol. 37, no. 2, pp. 424–438, Feb. 2019 (DOI: `10.1007/s10878-018-0336-0`).
5. G. Barequet, G. Rote, and M. Shalah, "An improved upper bound on the growth constant of polyiamonds," *Acta Mathematica Universitatis Comenianae*, vol. 88, no. 3, pp. 429–436, 2019.
6. V. Bui, "The number of polyiamonds is supermultiplicative," *The Electronic Journal of Combinatorics*, vol. 30, no. 4, 2023 (DOI: `10.37236/12028`).
7. V. Bui, "A short proof of an upper bound on the growth constant of polyiamonds," `arXiv:2510.06806`, Oct. 2025.
8. V. Bui, "A convolutional approach to bounding the number of polyominoes," `arXiv:2511.00461`, Nov. 2025.
9. L. Collatz, "Einschließungssatz für die charakteristischen Zahlen von Matrizen," *Mathematische Zeitschrift*, vol. 48, no. 1, pp. 221–226, 1942 (DOI: `10.1007/BF01180013`).
10. H. Wielandt, "Unzerlegbare, nicht negative Matrizen," *Mathematische Zeitschrift*, vol. 52, no. 1, pp. 642–648, 1950 (DOI: `10.1007/BF02230720`).
