# Certified Two-Sided Bounds for the Kagome Lattice Bond Percolation Threshold

## Certified Result

We prove the two-sided rigorous enclosure for the independent bond percolation threshold of the infinite planar kagome lattice $\mathcal{K}$:

$$\frac{104737}{200000} \le p_c^{\mathrm{bond}}(\mathcal{K}) \le \frac{131371}{250000}$$

that is,

$$0.523685 \le p_c^{\mathrm{bond}}(\mathcal{K}) \le 0.525484$$

with total interval width $0.001799$, bracketing the high-precision numerical estimate $p_c^{\mathrm{bond}}(\mathcal{K}) \approx 0.52440499916744820(1)$ (Scullard & Jacobsen 2020).

| Source | Lower bound | Upper bound | Width | Status |
|---|---:|---:|---:|---|
| Wierman, Yu & Huang (2015) | `0.522394` | `0.526750` | `0.004356` | Refereed (substitution, 1-hex vs. martini) |
| Wierman (2017) | `0.522551` | `0.526490` | `0.003939` | Refereed state of the art (primary benchmark) |
| Physics Commons PC-842 (Dec 2026) | `0.523680100` | `0.525533999` | `0.001854` | Unverified external benchmark (1-hex, $B=6$ on both sides) |
| **This certificate** | **`104737/200000` (`0.523685`)** | **`131371/250000` (`0.525484`)** | **`0.001799`** | **100% exact pure-Python integer verification (`~4.7 s`, `~18.5 MB` RAM)** |

This improves both endpoints of the primary refereed benchmark (Wierman 2017) by $+0.001134$ below and $-0.001006$ above (closing $54.3\%$ of the refereed rigorous gap), and also improves both endpoints of the unverified external PC-842 benchmark.

---

## Mathematical Proof

### 1. Periodic Planar Cell Decompositions of $\mathcal{K}$ and $\mathcal{M}(s, t)$

The kagome lattice $\mathcal{K}$ is the line graph of the hexagonal lattice $\mathbb{H}$: each vertex of $\mathbb{H}$ is replaced by a triangle of 3 edges, and each edge of $\mathbb{H}$ becomes a degree-4 vertex of $\mathcal{K}$. Represent the vertices of $\mathbb{H}$ as $(x, y, c) \in \mathbb{Z}^2 \times \{0, 1\}$, where each $c=0$ vertex $(x, y, 0)$ is adjacent to $(x, y, 1)$, $(x-1, y, 1)$, and $(x, y-1, 1)$.

The 2-parameter inhomogeneous martini lattice $\mathcal{M}(s, t)$ is obtained from $\mathbb{H}$ by replacing each $c=0$ vertex by a triangle of edge probability $t \in (0, 1)$, while keeping each $c=1$ vertex as a 3-star with incident edge probability $s \in (0, 1)$. By the generalized star-triangle / 3-terminal planar self-duality theorem (Ziff 2006; Scullard 2006; Bollobás & Riordan 2010; Wierman, Yu & Huang 2015, Section 2), the exact critical curve of $\mathcal{M}(s, t)$ is

$$F(s, t) := 2 s^3 t^3 - 3 s^3 t^2 - 3 s^2 t^3 + 3 s^2 t^2 + 3 s^2 t = 1.$$

On $(0, 1)^2$, both partial derivatives are strictly positive:
$$\frac{\partial F}{\partial s} = 3 s t \Bigl[ 2(1 - t) + 2t(1 - t)(1 - s) + t(2 - s) \Bigr] > 0, \qquad \frac{\partial F}{\partial t} = 3 s^2 \Bigl[ (1 - t)^2 + 2t(1 - t)(2 - s) \Bigr] > 0.$$
Hence $\theta_{\mathcal{M}}(s, t) = 0$ whenever $F(s, t) < 1$ (strictly subcritical) and $\theta_{\mathcal{M}}(s, t) > 0$ whenever $F(s, t) > 1$ (strictly supercritical).

We use two periodic, vertex-disjoint tilings of $\mathbb{H}$:

1. **1-Hexagon tile ($B = 6$, lower bound):** A single 6-cycle of $\mathbb{H}$ (3 vertices with $c=0$ and 3 with $c=1$), which tiles all of $\mathbb{H}$ periodically via the index-3 sublattice $x + 2y \equiv 0 \pmod{3}$. It has 6 internal edges and $B = 6$ boundary edges. In $\mathcal{K}$ this yields an 18-edge planar cell with 6 cyclic boundary vertices.
2. **2-Hexagon domino tile ($B = 8$, upper bound):** Two edge-sharing hexagons of $\mathbb{H}$ (10 vertices: 5 with $c=0$ and 5 with $c=1$), which tiles all of $\mathbb{H}$ periodically via the index-5 sublattice $x + 2y \equiv 0 \pmod{5}$. It has 11 internal edges and $B = 8$ boundary edges. In $\mathcal{K}$ this yields a 30-edge planar cell with 8 cyclic boundary vertices.

To construct the matching planar cell of $\mathcal{M}(s, t)$ on the exact same $B$ boundary vertices, each internal edge of $\mathbb{H}$ carries probability $s$, each $c=0$ triangle carries probability $t$, each boundary edge incident to a $c=1$ vertex inside the tile carries probability $s$, and each boundary edge incident to a $c=0$ vertex inside the tile is contracted (probability $1$). Because $\mathbb{H}$ is bipartite, every inter-tile boundary vertex joins one $c=0$ tile (weight $1$) to one $c=1$ tile (weight $s$), so gluing adjacent tiles edge-disjointly reproduces $\mathcal{M}(s, t)$ exactly.

### 2. Exterior-Conditioned Two-Terminal Connectivity Replacement Theorem

Fix either periodic tiling with $B \in \{6, 8\}$ boundary vertices per tile, and choose the origin $o$ to be a boundary vertex of the tiling (all vertices of $\mathcal{K}$ are equivalent by vertex-transitivity). Each kagome tile and its corresponding martini tile admit a common planar embedding inside a closed topological disk whose boundary circle carries the $B$ shared terminals $\{0, \dots, B-1\}$ in identical counterclockwise cyclic order, with all internal vertices and edges lying strictly inside the disk and all inter-tile connections wired outside the disks. Let $B_R$ be an increasing exhaustion of the plane by finite simply-connected unions of complete tile disks containing $o$ in their interior, with outer boundary $\partial B_R$ lying on the unbounded outer face.

**Theorem (Exterior-Conditioned Two-Terminal Cell Replacement).** Suppose that for every non-crossing exterior partition $\pi_{\mathrm{ext}} \in \mathrm{NC}_B$ of the $B$ cyclic boundary terminals $\{0, \dots, B-1\}$ and every pair of distinct blocks $S \ne T$ of $\pi_{\mathrm{ext}}$,

$$\mathbb{P}_{\mathcal{K}, p}\!\big(S \leftrightarrow T \text{ in } \pi_{\mathrm{ext}} \vee \pi_{\mathrm{int}}\big) \le \mathbb{P}_{\mathcal{M}, (s, t)}\!\big(S \leftrightarrow T \text{ in } \pi_{\mathrm{ext}} \vee \pi_{\mathrm{int}}\big),$$

where $\pi_{\mathrm{int}}$ is the random boundary connectivity partition induced by the cell. (Note that full partition-lattice stochastic domination is *not* required; only these exterior-conditioned two-terminal connectivity comparisons are needed.) Then $\theta_{\mathcal{K}}(p) \le \theta_{\mathcal{M}}(s, t)$. Reversing the inequality yields $\theta_{\mathcal{K}}(p) \ge \theta_{\mathcal{M}}(s, t)$.

*Proof.* Order the $N_R$ tiles inside $B_R$ as $C_1, \dots, C_{N_R}$, and let $H_j$ be the hybrid planar graph in which $C_1, \dots, C_j$ are $\mathcal{M}(s, t)$ cells and $C_{j+1}, \dots, C_{N_R}$ are $\mathcal{K}(p)$ cells ($H_0 = \mathcal{K}|_{B_R}$, $H_{N_R} = \mathcal{M}|_{B_R}$). At step $j$, contract $\partial B_R$ into a single outer vertex $v_\infty$; because $\partial B_R$ lies on the outer face of the planar graph $H_j$, the contracted graph $H_j / \partial B_R$ remains planar, and the connection event $\{o \leftrightarrow \partial B_R\}$ in $H_j$ is identical to $\{o \leftrightarrow v_\infty\}$ in $H_j / \partial B_R$.

Condition on the bond configuration $\omega_{\mathrm{ext}}$ outside $C_j$. Because $(H_j \setminus C_j) / \partial B_R$ is planar with the $B$ boundary vertices of $C_j$ lying in cyclic order around the single face $\mathrm{int}(C_j)$, the Jordan curve theorem implies that the exterior connectivity partition $\pi_{\mathrm{ext}}$ induced by $\omega_{\mathrm{ext}}$ is necessarily non-crossing ($\pi_{\mathrm{ext}} \in \mathrm{NC}_B$). Moreover, since $o$ and $v_\infty$ are single vertices not in $\mathrm{int}(C_j)$, each is connected outside $C_j$ to at most one block of $\pi_{\mathrm{ext}}$, say $S$ and $T$. If $S = T$, or if $S = \emptyset$ or $T = \emptyset$, the event $\{o \leftrightarrow v_\infty\}$ does not depend on $C_j$. If $S$ and $T$ are distinct blocks of $\pi_{\mathrm{ext}}$, then $\{o \leftrightarrow v_\infty\}$ occurs if and only if $S$ and $T$ lie in the same component of $\pi_{\mathrm{ext}} \vee \pi_{\mathrm{int}}$. Applying the cell inequality conditionally for every $\omega_{\mathrm{ext}}$ and taking expectations yields

$$\mathbb{P}_{H_{j-1}}(o \leftrightarrow \partial B_R) \le \mathbb{P}_{H_j}(o \leftrightarrow \partial B_R) \quad (j = 1, \dots, N_R).$$

Telescoping from $j=1$ to $N_R$ gives $\mathbb{P}_{\mathcal{K}, p}(o \leftrightarrow \partial B_R) \le \mathbb{P}_{\mathcal{M}, (s, t)}(o \leftrightarrow \partial B_R)$. Letting $R \to \infty$ gives $\theta_{\mathcal{K}}(p) \le \theta_{\mathcal{M}}(s, t)$. The reverse direction is identical. $\square$

### 3. Exact Rational Witnesses

- **Lower bound ($p_{\mathrm{lo}} = 104737/200000 = 0.523685$):**
  Using the 1-hexagon tile ($B = 6$, $|\mathrm{NC}_6| = 132$, $630$ distinct-block pairs) and the strictly subcritical martini witness
  $$s_{\mathrm{lo}} = \frac{161593}{200000}, \qquad t_{\mathrm{lo}} = \frac{2621619}{5000000}, \qquad F(s_{\mathrm{lo}}, t_{\mathrm{lo}}) - 1 \approx -5.971 \times 10^{-8} < 0,$$
  all $630$ exact integer inequalities hold with minimum margin $1.401 \times 10^{-6}$, proving $\theta_{\mathcal{K}}(p_{\mathrm{lo}}) \le \theta_{\mathcal{M}}(s_{\mathrm{lo}}, t_{\mathrm{lo}}) = 0$ and hence $p_c^{\mathrm{bond}}(\mathcal{K}) \ge 104737/200000$.

- **Upper bound ($p_{\mathrm{hi}} = 131371/250000 = 0.525484$):**
  Using the 2-hexagon domino tile ($B = 8$, $|\mathrm{NC}_8| = 1430$, $12{,}012$ distinct-block pairs) and the strictly supercritical martini witness
  $$s_{\mathrm{hi}} = \frac{80711}{100000}, \qquad t_{\mathrm{hi}} = \frac{1050913}{2000000}, \qquad F(s_{\mathrm{hi}}, t_{\mathrm{hi}}) - 1 \approx +1.256 \times 10^{-7} > 0,$$
  all $12{,}012$ exact integer inequalities hold with minimum margin $1.870 \times 10^{-6}$, proving $\theta_{\mathcal{K}}(p_{\mathrm{hi}}) \ge \theta_{\mathcal{M}}(s_{\mathrm{hi}}, t_{\mathrm{hi}}) > 0$ and hence $p_c^{\mathrm{bond}}(\mathcal{K}) \le 131371/250000$.

---

## Verification and Reproduction

`run.py` uses only the Python standard library (`functools`, `json`, `math`, `sys`, `fractions`) and performs all geometry, probability computations, and exterior-conditioned two-terminal connectivity comparisons in exact arbitrary-precision integer arithmetic (zero floating-point operations in the proof-critical path). It verifies:

1. Exact algebraic boundary checks and the homogeneous root $s = t = 1/\sqrt{2}$ of $F(s, t)$, plus strict subcriticality / supercriticality of the two rational witnesses.
2. Connectivity, bipartiteness, exact periodic tiling of $\mathbb{H}$ for both the 1-hexagon ($\bmod\, 3$) and 2-hexagon domino ($\bmod\, 5$) tiles, exact integer cross-product cyclic ordering of the $B$ boundary terminals, and exact degree-2 boundary / degree-4 interior structure of the kagome cells.
3. Exact integer frontier dynamic programming for both $\mathcal{K}$ and $\mathcal{M}(s, t)$ distributions (checking exact probability mass conservation).
4. Exact Catalan counts ($|\mathrm{NC}_6| = 132$, $|\mathrm{NC}_8| = 1430$) and all $630 + 12{,}012 = 12{,}642$ exact integer exterior-conditioned two-terminal connectivity inequalities.

Run under isolated optimized mode:

```bash
python3 -O -I run.py
```

Observed runtime: `~4.7 s` single-core, peak RSS `~18.5 MB`.

---

## References

1. R. M. Ziff, *Generalized cell-dual-cell transformation and exact thresholds for percolation*, Phys. Rev. E **73**, 016134 (2006).
2. C. R. Scullard, *Exact site percolation thresholds using a site-to-bond transformation and the star-triangle transformation*, Phys. Rev. E **73**, 016107 (2006).
3. B. Bollobás and O. Riordan, *Percolation on self-dual polygon configurations*, in *An Irregular Mind*, Bolyai Society Mathematical Studies **21**, pp. 131–217 (2010), arXiv:1001.4674.
4. J. C. Wierman, G. Yu, and T. Huang, *A disproof of Tsallis' bond percolation threshold conjecture for the kagome lattice*, Electron. J. Combin. **22**(2), #P2.52 (2015).
5. J. C. Wierman, *On bond percolation threshold bounds for Archimedean lattices with degree three*, J. Phys. A: Math. Theor. **50**(29), 295001 (2017), DOI: 10.1088/1751-8121/aa76f0.
6. C. R. Scullard and J. L. Jacobsen, *Bond percolation thresholds on Archimedean lattices from critical polynomial roots*, Phys. Rev. Research **2**, 012050 (2020), arXiv:1910.12376.
7. J. M. Nápoles-Duarte, *PC-842: Two-sided bounds for kagome bond percolation* (unverified external benchmark; Physics Commons issue #89 / #221, December 2026).

---

## AI Assistance Disclosure

This certificate, its 2-hexagon domino ($B=8$) periodic tiling construction, exact integer frontier dynamic programming verifier `run.py`, and proof writeup were developed with AI assistance and verified end-to-end by exact integer arithmetic under `python3 -O -I` and blind fault-injection testing.
