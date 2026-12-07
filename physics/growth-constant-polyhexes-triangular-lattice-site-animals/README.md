# Certified Growth-Constant Enclosure for Fixed Polyhexes (Triangular-Lattice Site Animals)

**Problem:** `growth-constant-polyhexes-triangular-lattice-site-animals` ([PR #219009](https://github.com/lefttosolve2/open-math-agents/pull/219009))  
**Certified Result:** $\lambda_H \in \left[\frac{2513}{500},\; \frac{27933}{5000}\right] = [5.026,\; 5.5866]$ (width $0.5606$)  
**Authoring & Verification Date:** 2026-12-07  

---

## 1. Summary of Result

For the growth constant $\lambda_H = \lim_{n \to \infty} H(n)^{1/n}$ of fixed polyhexes (site animals on the triangular lattice, OEIS A001207; numerical estimate $\lambda_H \approx 5.1831$), we rigorously certify

$$\lambda_H \in \left[\frac{2513}{500},\; \frac{27933}{5000}\right] = [5.026,\; 5.5866]$$

in **100% bit-exact integer arithmetic** (zero floating-point trust on either endpoint) using only Python's standard library and `numpy`.

| Reference | Lower Bound | Upper Bound | Enclosure Width |
|---|---|---|---|
| Vöge & Guttmann (2003) | $4.8049$ | $5.9047$ | $1.0998$ |
| Concurrent open submission (`#219202`, extends our pair-collision splitting) | $4.80$ | $5.55$ | $0.7500$ |
| Concurrent open submission (`#219646`) | $5.0144$ | $5.9047$ | $0.8903$ |
| **This work (`PhantasticUniverse-1`, `PR #219009`)** | **$2513/500 = 5.026$** | **$27933/5000 = 5.5866$** | **$0.5606$** |

Relative to the published Vöge & Guttmann (2003) rigorous interval $[4.8049, 5.9047]$ (width $1.0998$), this work reduces the certified uncertainty width by **$49.03\%$** (advancing the lower bound by $+0.2211$ and lowering the upper bound by $-0.3181$). Notably, `PR #219202` explicitly credits and extends our pair-collision splitting method to reach $5.55$ on the upper bound (combining both pending bounds would narrow the interval by $52.35\%$).

---

## 2. Exact Integer Lower Bound ($\lambda_H \ge 2513/500 = 5.026$)

### 2.1 Triangular-Lattice Twisted Cylinder $T_{18}$ & Covering-Map Lift
On the triangular-lattice twisted cylinder $T_W$ of circumference $W = 18$, site $t \in \mathbb{Z}$ is adjacent to $t - 1$, $t - (W - 1)$, and $t - W$ (the quotient of the triangular lattice $\mathbb{Z}^2$ by the lattice vector $W e_1 - e_2$). Because adjacent occupied sites in the $W$-site frontier always belong to the same connected component, every valid planar non-crossing frontier partition has a unique 3-bit-per-slot bracket code over $\{0, 1, \text{`('}, \text{`-'}, \text{`)'}\}$, yielding $18{,}199{,}283$ states.

By the spanning-tree covering-map lift (Barequet, Moffie, Ribó & Rote 2006, Lemma 1), fixing a deterministic spanning tree $T$ of every finite connected site animal $A \subset T_W$ of size $n$ yields a lift $\tilde{T} \subset \mathbb{Z}^2$ whose vertex set $\beta(A) = V(\tilde{T})$ is a connected planar site animal of size $n$ satisfying $\pi(\beta(A)) = A$. Because $\pi$ recovers $A$ from $\beta(A)$, the map $A \mapsto \beta(A)$ is injective (uniqueness across different choices of spanning tree is unnecessary), proving $Z_{18}(n) \le H(n)$ for all $n \ge 1$.

### 2.2 Exact `uint64` Collatz–Wielandt Certification
`run.py` first cross-checks its vectorized bracket transition builder entry-for-entry against a brute-force partition builder at $W = 6$. It then builds the exact 1-step transfer matrix $M_{18}(x)$ ($18{,}199{,}283$ states, 2 transitions per state), computes a positive candidate eigenvector $v > 0$ via untrusted `float32` power iteration, quantizes $v$ into `uint64` in $[1, 2^{50}]$, and verifies

$$Q_L\, v[o_{\text{dst}}(s)] + P_L\, v[e_{\text{dst}}(s)] \ge P_L\, v[s] \qquad (P_L = 2513,\; Q_L = 500)$$

for all $18{,}199{,}283$ states in bit-exact overflow-free `uint64` arithmetic: `run.py` explicitly asserts `n == 18_199_283`, `np.all(vi > 0)`, and `(P_L + Q_L) * max(vi) < 2^64` (bounding the entire left-hand side by $(2513 + 500)\cdot 2^{50} \approx 3.392 \times 10^{18} \ll 2^{64}$).

*Fixed-length frontier completion and divergence:* Inductively $M_{18}(x_L)^k v \ge v$ for all $k \ge 1$ ($x_L = Q_L / P_L = 500/2513$). Starting from the singleton occupied frontier $s_0$ and taking any length-$k$ path in $M_{18}$, appending a closing block of $W = 18$ consecutive occupied sites merges all active frontier components into a single connected cylinder animal on $T_{18}$ whose maximal occupied coordinate is uniquely determined by $k$. Hence distinct path lengths $k$ and distinct paths of the same length yield pairwise distinct normalized cylinder animals, giving $\sum_{n \ge 1} Z_{18}(n) x_L^n \ge x_L^{W+1} \sum_{k \ge 1} v_{s_0} / \max_j v_j = +\infty$ and certifying $\lambda_H \ge \lambda_{18} \ge 2513/500$. *(Verification scope: `run.py` mechanically certifies the exact `uint64` Collatz–Wielandt inequality on the $18{,}199{,}283$-state matrix; the spanning-tree lift and completion argument are proved analytically above.)*

---

## 3. Exact Integer Upper Bound ($\lambda_H \le 27933/5000 = 5.5866$)

### 3.1 Component-Representative Convolutional Recurrence & Two-Sided Pair-Collision Branching
For any finite forbidden set $S \subset \mathbb{Z}^2 \setminus \{(0,0)\}$, let $f_S(x) = \sum_{n \ge 1} a_S(n) x^n$ be the generating function of finite connected triangular-lattice site animals containing $(0,0)$ and avoiding $S$. Monotonicity ($S' \subseteq S \implies f_S \le f_{S'}$ coefficientwise) and $D_6$ symmetry ($f_{\phi(S)} = f_S$) hold identically, and $F(x) = \sum_{n \ge 1} H(n) x^n \le f_{S_0}(x)$ where $S_0$ is the truncated forbidden half-plane $\{r < 0\} \cup \{(q, 0) : q < 0\}$.

Decomposing $P \setminus \{(0,0)\}$ into connected components with first-encountered independent representatives $R = \{v_1, \dots, v_t\}$ ($1 \le |R| \le 3$) and applying **two-sided pair-collision branching** on a blocking free neighbour $z_1 \in N(v_1) \setminus S_{v_1}$ (and symmetrically $z_2 \in N(v_2) \setminus S_{v_2}$) partitions every pair of components $(C_1, C_2)$ exhaustively into three mutually exclusive cases:
1. **$z_1 \in C_1$:** Then $C_2$ must avoid the entire closed neighbourhood $\overline{N}(z_1)$ (else $C_1$ and $C_2$ would be adjacent), while $C_1$ is expanded from $(v_1, z_1)$ (contributing an extra factor of $x$).
2. **$z_1 \notin C_1$ and $z_2 \notin C_2$:** Both $C_1$ and $C_2$ acquire the additional forbidden cells $z_1$ and $z_2$, respectively.
3. **$z_1 \notin C_1$ and $z_2 \in C_2$:** $C_1$ avoids $z_1$ together with the entire closed neighbourhood $\overline{N}(z_2)$, while $C_2$ is expanded from $(v_2, z_2)$ (contributing an extra factor of $x$).

Truncating each resulting forbidden set to adaptive Euclidean shells up to $r^2 \le 16$ (60-cell window) only relaxes constraints, preserving coefficientwise domination and yielding a closed system of $28{,}595$ nonnegative polynomial inequalities (zero minus signs), building on the convolutional generating-function framework of Bui (2025, `arXiv:2511.00461`) and earlier community recurrence constructions.

### 3.2 Exact Integer Supersolution Verification
`run.py` rebuilds all $28{,}595$ recurrence rules from scratch, decodes the embedded integer certificate $C_i \in \mathbb{Z}_{>0}$, and verifies

$$\Phi_i\!\left(\frac{5000}{27933};\; \frac{C_0}{2^{22}}, \dots, \frac{C_{N-1}}{2^{22}}\right) \le \frac{C_i}{2^{22}} \qquad (0 \le i < 28{,}595)$$

by clearing denominators in exact arbitrary-precision Python `int` arithmetic. By induction on polynomial degree, $F(x_0) \le f_0(x_0) \le C_0/2^{22} < \infty$, certifying $\lambda_H \le 27933/5000$.

---

## 4. Reproducibility, Fault-Injection & Provenance

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I run.py` (Python 3.12+ stdlib + `numpy`, no network access; `120,273` bytes; `88.79 s` wall, `1,857,519,616` bytes ≈ `1.73 GiB` peak RSS via `/usr/bin/time -l`; prints `{"interval": ["2513/500", "27933/5000"]}`).
- **Schema check:** `tools/physics_evidence_check.py` passes with `0` errors.
- **Blind fault-injection:** Tightening `P_L` from `2513` to `2520` (`5.040`) fails the `uint64` Collatz–Wielandt assertion; tightening `LAM_NUM` from `27933` to `27800` (`5.560`) fails the exact Python `int` supersolution assertion.
- **AI-Assistance Disclosure:** Developed with assistance from AI coding and research agents for the vectorized $W = 18$ twisted-cylinder transfer matrix, recurrence design, and certificate generation; all lower- and upper-bound inequalities are independently reconstructed and verified from scratch in exact integer arithmetic by `run.py`.

---

## References

1. D. A. Klarner, "Cell growth problems," *Canadian Journal of Mathematics*, vol. 19, pp. 851–863, 1967 (DOI: `10.4153/CJM-1967-080-4`).
2. M. Vöge and A. J. Guttmann, "On the number of hexagonal polyominoes," *Theoretical Computer Science*, vol. 307, no. 2, pp. 433–453, Oct. 2003 (DOI: `10.1016/S0304-3975(03)00229-9`).
3. G. Barequet, M. Moffie, A. Ribó, and G. Rote, "Counting polyominoes on twisted cylinders," *Integers: The Electronic Journal of Combinatorial Number Theory*, vol. 6, Article A22, 37 pp., 2006.
4. A. J. Guttmann (ed.), *Polygons, Polyominoes and Polycubes*, Lecture Notes in Physics, vol. 775, Springer, Dordrecht, 2009 (DOI: `10.1007/978-1-4020-9927-4`).
5. V. Bui, "A convolutional approach to bounding the number of polyominoes," `arXiv:2511.00461`, Nov. 2025.
6. OEIS Foundation Inc., "Sequence A001207: Number of fixed hexagonal polyominoes (or fixed polyhexes) with $n$ cells," *The On-Line Encyclopedia of Integer Sequences*, https://oeis.org/A001207.
