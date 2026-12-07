# Certified Enclosure $e_0 \in [-0.593674, -0.490285]$ for the Spin-1/2 Triangular Heisenberg Antiferromagnet

## Result
We rigorously certify that the thermodynamic ground-state energy per site $e_0 = \lim_{L \to \infty} E_0(L) / L^2$ of the spin-1/2 nearest-neighbour Heisenberg antiferromagnet $H_L = \sum_{\langle i,j \rangle} \mathbf{S}_i \cdot \mathbf{S}_j$ ($J = 1$) on the triangular lattice satisfies

$$e_0 \in [-0.593674,\ -0.490285].$$

The principal contribution of this submission is the symmetry-canceling dual-operator / noncommutative-SOS **lower bound** $e_0 \ge -0.593674$ on a 12-site cluster, which clears the $-0.60$ progress milestone and improves on the elementary 21-site triangle cluster bound ($-0.641350$) by $+0.047676$ (closing $52.2\%$ of the gap to the thermodynamic estimate $e_0 \approx -0.550$). For the variational upper bound, we note that a stronger checker-verified Clifford-augmented MPS upper bound of $-0.51804$ has been reported on Physics Commons (issue #204); our self-contained 360-site MPS upper bound $-0.490285$ is certified here in 100% exact integer / rational arithmetic to provide a complete, zero-floating-point-trust two-sided enclosure.

## 1. Certified Lower Bound ($e_0 \ge -0.593674$)

### Dual Symmetry-Averaged Decomposition
Let $C = \{0, 1, 2, 3\} \times \{0, 1, 2\}$ be the $12$-site ($3 \times 4$) parallelogram cluster on the triangular lattice (bond directions $e_1 = (1, 0)$, $e_2 = (0, 1)$, $e_3 = (1, -1)$), containing $9$, $8$, and $6$ nearest-neighbour bonds in the three directions respectively. Define the base cluster Hamiltonian
$$H_0 = \frac{1}{9}\sum_{\langle i,j \rangle \parallel e_1} \mathbf{S}_i \cdot \mathbf{S}_j + \frac{1}{8}\sum_{\langle i,j \rangle \parallel e_2} \mathbf{S}_i \cdot \mathbf{S}_j + \frac{1}{6}\sum_{\langle i,j \rangle \parallel e_3} \mathbf{S}_i \cdot \mathbf{S}_j,$$
so that $\sum_{r \in \Lambda_L} T_r(H_0) = H_L$ identically on every periodic $L \times L$ lattice $\Lambda_L$ ($L \ge 4$).

We augment $H_0$ with four exact zero-average symmetry-difference operators supported inside $C$:
- $\Delta_x = O_x(L) - O_x(R)$, where $L = \{0,1,2\}\times\{0,1,2\}$ ($9$ sites) and $R = L + (1,0)$;
- $\Delta_y = O_y(B) - O_y(T)$, where $B = \{0,1,2,3\}\times\{0,1\}$ ($8$ sites) and $T = B + (0,1)$;
- $\Delta_d = O_d(D_1) - O_d(D_2)$, where $D_1 = \{0,1,2\}\times\{1,2\}$ ($6$ sites) and $D_2 = D_1 + (1,-1)$;
- $\Delta_h = O_h(\mathrm{hex}_0) - O_h(\mathrm{rot}_{60^\circ}(\mathrm{hex}_0))$, where $\mathrm{hex}_0$ is the $7$-site hexagon centred at $(1,1) \in C$.

Each $O_\alpha$ is real symmetric, $S_z$-conserving, spin-flip invariant, and quantized to exact rationals with denominator $Q_{\mathrm{dual}} = 10^6$. On any periodic lattice $\Lambda_L$:
- $\sum_{r \in \Lambda_L} T_r(\Delta_x) = \sum_{r \in \Lambda_L} T_r(\Delta_y) = \sum_{r \in \Lambda_L} T_r(\Delta_d) = 0$ by translation invariance;
- $\sum_{g \in D_6} g(\Delta_h) = 0$ by $D_6$ point-group invariance of the triangular lattice.

Hence $H_L = \frac{1}{12} \sum_{g \in D_6} \sum_{r \in \Lambda_L} g\bigl(T_r(H_{\mathrm{eff}})\bigr)$ for $H_{\mathrm{eff}} = H_0 + \Delta_x + \Delta_y + \Delta_d + \Delta_h$, which implies $E_0(L)/L^2 \ge \lambda_{\min}(H_{\mathrm{eff}})$ for all $L \ge 4$, and therefore $e_0 \ge \lambda_{\min}(H_{\mathrm{eff}})$.

### Exact Integer Cholesky Certification (Zero Floating-Point Trust)
Because $H_{\mathrm{eff}}$ commutes with total $S_z$ and global spin-flip $\prod_i \sigma_i^x$, its spectrum is the union of the spectra on the $7$ sectors $n_\uparrow \in \{6, 7, 8, 9, 10, 11, 12\}$ (dimensions $924, 792, 495, 220, 66, 12, 1$). In each sector, $D_H H_{\mathrm{eff}}$ is an exact integer matrix ($D_H = 288 \cdot 10^6$). Given a rational shift $\mu$ and an integer-rounded lower-triangular matrix $L_{\mathrm{int}}$ at scale $S = 2^{20}$:
1. $P_{\mathrm{int}} = L_{\mathrm{int}} L_{\mathrm{int}}^T$ is computed **bit-exactly** via 12-bit Ozaki splitting in IEEE-754 `float64` (every partial sum has magnitude $< 2^{34} \ll 2^{53}$, verified for exact integrality).
2. The exact integer residual $R_{\mathrm{int}} = c_1 (D_H H_{\mathrm{eff}} - \mu D_H I) - c_2 P_{\mathrm{int}}$ (with $g = \gcd(S^2, D_H)$, $c_1 = S^2/g$, $c_2 = D_H/g$) is formed in overflow-checked `int64`.
3. Since $L_{\mathrm{int}} L_{\mathrm{int}}^T \succeq 0$, Weyl's inequality and Gershgorin's bound $\|R\|_2 \le \|R\|_\infty = \max_i \sum_j |R_{ij}|$ certify $\lambda_{\min}(H_{\mathrm{eff}}) \ge \mu - \|R_{\mathrm{int}}\|_\infty / (c_1 D_H)$ in exact `Fraction` arithmetic.

## 2. Certified Upper Bound ($e_0 \le -0.490285$)
We evaluate an explicit finite open-boundary matrix product state $|\psi\rangle$ on the $6 \times 60$ ($360$-site) open parallelogram (column physical dimension $d = 2^6 = 64$, bond dimension $\chi = 12$, tensor entries exact integers divided by $10^4$). Tiling $\Lambda_L$ with copies of the $6 \times 60$ parallelogram and taking the product of independently $SU(2)$-averaged copies of $|\psi\rangle$ gives zero expectation value on every inter-cluster bond while preserving every intra-cluster bond energy, proving $e_0 \le \langle \psi | H_{\mathrm{open}}(6 \times 60) | \psi \rangle / (360 \langle \psi | \psi \rangle)$.

The transfer matrices $E$, $E_{H_1}$, and single-site operator transfer matrices are constructed in exact `int64` arithmetic (overflow-guarded, with all entries $< 2^{23}$), the inter-column transfer matrix $E_{\mathrm{inter}}$ is accumulated using bit-exact 2-limb Ozaki-split integer matrix products in exact Python `int`, and the contraction across all $L = 60$ columns is carried out in exact arbitrary-precision Python `int` arithmetic. The final energy per site $\langle \psi | H_{\mathrm{open}}(6 \times 60) | \psi \rangle / (360 \langle \psi | \psi \rangle)$ is formed as an exact `fractions.Fraction` and rounded outward (toward $+\infty$) to 6 decimal places, eliminating floating-point rounding error from the upper bound altogether.

## Runtime and Dependencies
`run.py` (~88 KB) runs in ~0.75 seconds on a single CPU core using Python 3.12 standard library and NumPy (no `mpmath`, no network access, peak memory < 300 MB).
