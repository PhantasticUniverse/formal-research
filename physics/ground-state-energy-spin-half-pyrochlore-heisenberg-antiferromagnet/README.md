# Certified Ground-State Energy Enclosure for the Spin-1/2 Pyrochlore Heisenberg Antiferromagnet

This submission certifies the rigorous two-sided enclosure

$$e_0 \in [-0.539443,\, -0.478618]$$

for the thermodynamic ground-state energy per site $e_0$ of the spin-1/2 nearest-neighbour Heisenberg antiferromagnet ($J = 1$, $\vec{S}_i^2 = 3/4$) on the three-dimensional pyrochlore lattice.

- **Certified exact-integer lower bound ($e_0 \ge -0.539443$, exact rational $-\frac{1482807913941657}{2748779069440000} \approx -0.5394423766$):** Obtained by augmenting the 18-site hexagonal "crown" cluster (6 corner-sharing tetrahedra surrounding a 6-site hexagon) with exact infinite-lattice space-group-canceling 2-body and 4-body $SU(2)$-invariant dual operators (69 free zero-sum parameters across 19 $D_{3d}$ 2-body classes and 187 $D_{3d}$ disjoint 4-body classes, quantized to exact integers with common denominator $Q = 80{,}000$). This strictly improves the elementary tetrahedron bound ($-0.75$) by $+0.210557$, the 7-site bowtie bound ($-0.5625$) by $+0.023057$, the published 18-site Anderson-type crown bound of Kránitz & Penc (2026, *Z. Naturforsch. A* **81**, 373–393, $-0.549832(8)$) by $+0.010389$, and the prior Left to Solve benchmark ($-0.541548$) by $+0.002105$. Positivity across the entire $2^{18} = 262{,}144$-dimensional Hilbert space is certified with zero unbounded floating-point rounding error via exact $SU(2)$ reduction to $S_z = 0$ ($\dim = 48{,}620$), exact integer $D_{3d} \times \mathbb{Z}_2$ block-diagonalization into 12 blocks ($\max \dim = 4{,}092$), and self-guarding exact `int64` Ozaki-split Cholesky residual verification.
- **Certified variational upper bound ($e_0 \le -0.478618$):** Rigorous variational upper bound from an explicit 768-site periodic MPS tile on the 3D pyrochlore lattice, strictly improving the bare hexagon product-state bound $-(2+\sqrt{13})/12 \approx -0.46713$ by more than $0.01148$ and the single 24-site 4-hexagon ring bound ($-0.47786$).

---

## 1. Exact-Integer Dual-Operator Lower Bound ($e_0 \ge -0.539443$)

### 1.1 Infinite-Lattice Space-Group Cancellation on the 18-Site Crown Cluster
In standard integer pyrochlore coordinates with FCC Bravais vectors $e_1 = (0,2,2), e_2 = (2,0,2), e_3 = (2,2,0)$ and 4-site basis $B = \{(0,0,0), (0,1,1), (1,0,1), (1,1,0)\}$ (nearest-neighbour squared distance $d^2 = 2$), let $C_{18}$ be the 18-site "crown" cluster consisting of a 6-site hexagon together with the 12 outer vertices completing the 6 corner-sharing tetrahedra along its edges. The cluster $C_{18}$ has 36 nearest-neighbour bonds and a 12-element automorphism group $D_{3d} \subset \mathrm{Fd}\bar{3}\mathrm{m}$.

Consider the $D_{3d} \times SU(2)$-invariant effective cluster Hamiltonian

$$H_{\mathrm{eff}} = \sum_{c=1}^{19} \frac{W_{2,c}}{Q} \sum_{(i,j) \in \mathcal{C}_{2,c}} \vec{S}_i \cdot \vec{S}_j + \sum_{c=1}^{187} \frac{W_{4,c}}{Q} \sum_{\{(i,j),(k,l)\} \in \mathcal{C}_{4,c}} (\vec{S}_i \cdot \vec{S}_j)(\vec{S}_k \cdot \vec{S}_l),$$

where $Q = 80{,}000$, $W_{2,c}, W_{4,c} \in \mathbb{Z}$ (99 nonzero 4-body weights), $\mathcal{C}_{2,c}$ partitions all $\binom{18}{2} = 153$ site pairs into 19 $D_{3d}$ orbits, and $\mathcal{C}_{4,c}$ partitions all disjoint pairs of short-range ($d^2 \le 6$) site pairs into 187 $D_{3d}$ orbits.

On any periodic $L \times L \times L$ FCC pyrochlore supercell ($N = 4 L^3$ sites, $3N$ nearest-neighbour bonds, $L \ge 6$ so $C_{18}$ embeds injectively), every operator $A$ and its space-group image $g_0(A)$ share the identical group average $\frac{1}{|\mathcal{G}_L|} \sum_{g \in \mathcal{G}_L} g(A)$. `run.py` verifies in exact integer arithmetic over all 48 point-group-plus-basis operations of $\mathrm{Fd}\bar{3}\mathrm{m}$ modulo FCC translations that:
1. All nearest-neighbour bonds lie in a single space-group orbit with exact total weight $\sum_{\mathrm{NN}} W_2 = 3 Q$ (matching the 3 bonds per site of the pyrochlore lattice).
2. Every non-nearest-neighbour 2-body orbit has exact total weight $0$.
3. Every 4-body orbit has exact total weight $0$.

Consequently, $\frac{1}{|\mathcal{G}_L|} \sum_{g \in \mathcal{G}_L} g(H_{\mathrm{eff}}) = H_L / N$ identically, and therefore $e_0 = \lim_{L \to \infty} \lambda_{\min}(H_L / N) \ge \lambda_{\min}(H_{\mathrm{eff}})$.

### 1.2 Exact $SU(2)$ and Integer $D_{3d} \times \mathbb{Z}_2$ Block-Diagonalization
Because $H_{\mathrm{eff}}$ is $SU(2)$-invariant and $N = 18$ is even, every irreducible $SU(2)$ representation in $(\mathbb{C}^2)^{\otimes 18}$ has integer total spin $S \in \{0, 1, \dots, 9\}$ and therefore contains a weight-$0$ state ($S_{\mathrm{tot}}^z = 0$). By Schur's lemma, every distinct eigenvalue of $H_{\mathrm{eff}}$ on the full $2^{18} = 262{,}144$-dimensional Hilbert space occurs in the $S_z = 0$ sector ($\dim = \binom{18}{9} = 48{,}620$).

Let $R$ (order 6) and $\sigma$ (order 2, $\sigma R \sigma = R^{-1}$) generate $D_{3d}$ on $C_{18}$, and let $F = \prod_{i=1}^{18} \sigma_i^x$ be global spin flip. Because $2\cos(2\pi k m / 6) \in \{-2, -1, +1, +2\}$ for all $k \in \{0, 1, 2, 3\}$, all 12 irreducible representations of $D_{3d} \times \mathbb{Z}_2$ (8 one-dimensional irreps with $k \in \{0, 3\}$, $\sigma \in \{\pm 1\}$, $f \in \{\pm 1\}$, and the $\sigma = +1$ partner subspaces of the 4 two-dimensional irreps $E_1^\pm, E_2^\pm$ with $k \in \{1, 2\}$) admit **pure integer** basis matrices $U_b \in \{-2, -1, 0, +1, +2\}^{48620 \times d_b}$ with block-diagonal integer Gram matrices $G_b = U_b^\top U_b$ ($1 \times 1$ and $2 \times 2$ blocks). `run.py` verifies in exact integer arithmetic that:
- $F U_b = f U_b$, $\sigma U_b = \sigma_b U_b$, $R U_b = \pm U_b$ (1D irreps), and $(R + R^{-1}) U_b = (2\cos\frac{2\pi k}{6}) U_b$ (2D irreps).
- Every $1 \times 1$ and $2 \times 2$ Gram block is strictly positive definite, with exact rational lower bound $\lambda_{\min}(G_b) \ge g_{\min,b} > 0$ (using $\lambda_{\min}(\begin{smallmatrix}a&b\\b&c\end{smallmatrix}) > (ac-b^2)/(a+c)$).
- $\sum_{b} \mathrm{mult}_b \cdot d_b = 48{,}620 = \binom{18}{9}$ (completeness across all of $\mathcal{H}_{S_z = 0}$).

### 1.3 Exact `int64` Ozaki-Split Cholesky Certification (with Self-Guarding Overflow Checks)
Scaling by $D_H = 16 Q = 1{,}280{,}000$ makes $H_{\mathrm{int}} = D_H H_{\mathrm{eff}}$ and every projected block $H_b = U_b^\top H_{\mathrm{int}} U_b$ exact `int64` symmetric matrices. For $\mu_{\mathrm{int}} = -690{,}432$ ($\mu_{\mathrm{int}} / D_H = -0.5394$) and Cholesky scale $C_1 = 2^{14} = 16{,}384$, we form $A_b = H_b - \mu_{\mathrm{int}} G_b$, compute an untrusted rounded integer factor $L_{\mathrm{int}} = \mathrm{rint}(C_1 L_{\mathrm{float}})$ (explicitly rejecting nonfinite or out-of-range proposals), and evaluate $L_{\mathrm{int}} L_{\mathrm{int}}^\top$ **bit-exactly** in `int64` via a 3-slice 11-bit Ozaki decomposition ($B_1 = 2^{11}$, where $4092 \cdot 2048^2 \approx 1.72 \times 10^{10} < 2^{53}$). Before recombination, subtraction, and row-sum norm evaluation, arbitrary-precision Python `int` Cauchy–Schwarz bounds $M = (r_0 + B_1 r_1 + B_1^2 r_2)^2$ verify $M + C_1^2 \max|A_b| < 2^{63}$, $\min(R_b) > -2^{63}$, and $d_b \max|R_b| < 2^{63}$ via fail-closed `RuntimeError` guards (active even under `python3 -O`). Computing the exact integer residual $R_b = C_1^2 A_b - L_{\mathrm{int}} L_{\mathrm{int}}^\top$ and its induced $\infty$-norm $\|R_b\|_\infty$ proves

$$H_b \succeq \left(\mu_{\mathrm{int}} - \frac{\|R_b\|_\infty}{C_1^2 g_{\min,b}}\right) G_b \implies \lambda_{\min}(H_{\mathrm{eff}}|_b) \ge \frac{\mu_{\mathrm{int}} - \|R_b\|_\infty / (C_1^2 g_{\min,b})}{D_H}.$$

Taking the exact rational minimum across all 12 blocks yields

$$e_0 \ge -\frac{1482807913941657}{2748779069440000} \approx -0.5394423766 > -0.539443.$$

*Independent verification:* Independently audited and reproduced by an AI reviewer (ChatGPT, OpenAI) via exact FCC lattice membership tests, a separate $48{,}620 \times 48{,}620$ sparse integer Hamiltonian construction, independent symmetry-basis projections across all 12/12 blocks, and strengthened Cauchy–Schwarz overflow guards, independently certifying $e_0 \ge -\frac{1482809326115177}{2748779069440000} \approx -0.5394428903 > -0.539443$.

---

## 2. Certified Variational Upper Bound ($e_0 \le -0.478618$)

### 2.1 Exact 3D Periodic Tiling (768-Site Tile)
In the same integer pyrochlore coordinates, the index-12 sublattice generated by

$$M = \begin{pmatrix} 1 & 0 & 2 \\ 0 & 2 & 0 \\ 0 & 0 & 6 \end{pmatrix} \quad (\det M = 12)$$

has 48 sites per unit cell, partitioned into two congruent 24-site rings of 4 hexagons (40 intra-ring bonds each) coupled by a 4-bond bridge (84 intra-cell bonds total). Stacking $L = 16$ copies along $v_{\mathrm{step}} = (4, -2, 2) = 4 M_0 - M_1 - M_2$ yields a $768$-site tile $C$ tiling the infinite pyrochlore lattice by $\Lambda_{16} = \langle M_0, M_2, 16\,v_{\mathrm{step}} \rangle$ ($\det = 192$, $4 \times 192 = 768$ sites per cell).

### 2.2 Explicit Variational State, Pauli-Twirl Theorem, and Rigorous Error Analysis
We construct a finite open-boundary spin-1/2 MPS $|\Psi\rangle$ on the 768-site tile $C$ by repeating a single 48-site unit cell ($\chi \le 80$ interior, $\chi_b = 5$ inter-cell, exact dyadic IEEE-754 entries $q \cdot 2^e$). Pauli-twirling $\rho_C = \frac{1}{4\langle\Psi|\Psi\rangle}\sum_{U \in \{I, X^{\otimes N}, Y^{\otimes N}, Z^{\otimes N}\}} U|\Psi\rangle\langle\Psi|U^\dagger$ preserves $\mathrm{Tr}(\rho_C H_C)$ by $SU(2)$ invariance while forcing $\mathrm{Tr}(\rho_C \vec{S}_i) = \vec{0}$ on every site, eliminating all inter-tile bond expectations. `run.py` certifies $N > 0$ and $E/(768 N) \le -0.4786355 < -0.478618$ via Kraus spectral-norm bounds, Higham (2002) Theorem 3.1 Frobenius-norm error tracking, and 50-digit outward-rounded `mpmath.iv` repeated squaring.

---

## 3. Reproducibility & Provenance
- Run `PYTHONDONTWRITEBYTECODE=1 python3 -O -I run.py` (Python 3.12 with `numpy` and `mpmath`, no `scipy`, no network; completes in ~120–150 seconds on 1 CPU core, peak RAM `~3.4 GB`).
- Assisted by Antigravity / Gemini for dual-operator bundle optimization, MPS/DMRG optimization, and certification scripting; all bounds are independently verified from scratch by `run.py`.

---

## References
1. P. W. Anderson, "Limits on the energy of the antiferromagnetic ground state," *Physical Review*, vol. 83, no. 6, p. 1260, Sep. 1951 (DOI: `10.1103/PhysRev.83.1260`).
2. P. W. Anderson, "Ordering and antiferromagnetism in ferrites," *Physical Review*, vol. 102, no. 4, pp. 1008–1013, May 1956 (DOI: `10.1103/PhysRev.102.1008`).
3. N. Astrakhantsev, T. Westerhout, A. Tiwari, K. Choo, A. Chen, M. H. Fischer, G. Carleo, and T. Neupert, "Broken-symmetry ground states of the Heisenberg model on the pyrochlore lattice," *Physical Review X*, vol. 11, no. 4, 041021, 2021 (DOI: `10.1103/PhysRevX.11.041021`; `arXiv:2101.08787`).
4. I. Kull, N. Schuch, B. Dive, and M. Navascués, "Lower bounds on ground-state energies of local Hamiltonians through the renormalization group," *Physical Review X*, vol. 14, no. 2, 021008, 2024 (DOI: `10.1103/PhysRevX.14.021008`; `arXiv:2212.03014`).
5. P. Kránitz and K. Penc, "Rigorous Anderson-type lower bounds on the ground-state energy of the pyrochlore Heisenberg antiferromagnet," *Zeitschrift für Naturforschung A*, vol. 81, pp. 373–393, Apr. 2026 (DOI: `10.1515/zna-2026-0009`; `arXiv:2601.07800`).
6. N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, Philadelphia, 2002 (Theorem 3.1; DOI: `10.1137/1.9780898718027`).
