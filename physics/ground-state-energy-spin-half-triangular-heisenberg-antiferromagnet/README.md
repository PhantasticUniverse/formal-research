# Certified Enclosure $e_0 \in [-0.579761, -0.490285]$ for the Spin-1/2 Triangular Heisenberg Antiferromagnet

## Result
We rigorously certify that the thermodynamic ground-state energy per site $e_0 = \lim_{L \to \infty} E_0(L) / L^2$ of the spin-1/2 nearest-neighbour Heisenberg antiferromagnet $H_L = \sum_{\langle i,j \rangle} \mathbf{S}_i \cdot \mathbf{S}_j$ ($J = 1$) on the 2D triangular lattice satisfies

$$e_0 \in [-0.579761,\ -0.490285].$$

- **Tightest certified lower bound in this archive ($e_0 \ge -0.579761$, exact rational $-\frac{224104578444331}{386547056640000} \approx -0.5797601472$):** Obtained on a 16-site $D_3$-symmetric hexagonal cluster (the 19-site hexagon minus 3 alternating corners) augmented with infinite-lattice space-group-canceling 2-body and 4-body $SU(2)$-invariant dual operators (287 free zero-sum parameters across 26 $D_3$ 2-body classes and 371 $D_3$ disjoint short-range $d^2 \le 4$ 4-body classes, quantized to exact integers with common denominator $Q = 40{,}000$). This improves on the elementary 21-site triangle cluster bound ($-0.641350$) by $+0.061589$ (closing $67.4\%$ of the gap to the numerical estimate $e_0 \approx -0.550$) and improves on our prior 12-site dual-operator bound ($-0.593674$) by $+0.013913$, cracking the $-0.580$ barrier.
- **Exact-integer variational upper bound ($e_0 \le -0.490285$):** Self-contained 360-site ($6 \times 60$) open-boundary MPS certified in 100% exact integer / `Fraction` arithmetic (we note that a stronger checker-verified Clifford-augmented MPS upper bound of $-0.51804$ has been reported on Physics Commons issue #204; our self-contained exact-integer upper bound provides a complete two-sided enclosure with zero unbounded floating-point rounding error in certification).

---

## 1. Exact-Integer Dual-Operator Lower Bound ($e_0 \ge -0.579761$)

### 1.1 Infinite-Lattice Space-Group Cancellation on the 16-Site Hexagonal Cluster
In integer triangular-lattice coordinates $(x, y)$ with basis $e_1 = (1, 0)$, $e_2 = (\frac{1}{2}, \frac{\sqrt{3}}{2})$ (exact squared distance $d^2 = \Delta x^2 + \Delta x \Delta y + \Delta y^2$), let $C_{16}$ be the 16-site cluster obtained by removing the 3 alternating corners $(2,0), (-2,2), (0,-2)$ from the 19-site hexagon $\{p : d^2(p, 0) \le 4\}$. $C_{16}$ has 33 nearest-neighbour bonds and automorphism group $D_3$ (order 6).

Define the $D_3 \times SU(2)$-invariant effective cluster Hamiltonian

$$H_{\mathrm{eff}} = \sum_{c=1}^{26} \frac{W_{2,c}}{Q} \sum_{(i,j) \in \mathcal{C}_{2,c}} \mathbf{S}_i \cdot \mathbf{S}_j + \sum_{c=1}^{371} \frac{W_{4,c}}{Q} \sum_{\{(i,j),(k,l)\} \in \mathcal{C}_{4,c}} (\mathbf{S}_i \cdot \mathbf{S}_j)(\mathbf{S}_k \cdot \mathbf{S}_l),$$

with $Q = 40{,}000$ and exact integer weights $W_{2,c}, W_{4,c} \in \mathbb{Z}$ (350 nonzero 4-body weights). `run.py` verifies in exact integer arithmetic over the full $D_6 \ltimes \mathbb{Z}^2$ space group that:
1. All nearest-neighbour bonds ($d^2 = 1$) lie in a single orbit with exact total weight $\sum_{\mathrm{NN}} W_2 = 3 Q$ (matching the 3 bonds per site of the triangular lattice).
2. Every non-nearest-neighbour 2-body orbit has exact total weight $0$.
3. Every 4-body orbit has exact total weight $0$.

By the orbit-stabilizer theorem, averaging $H_{\mathrm{eff}}$ over the space group of any periodic $L \times L$ lattice ($L \ge 6$) reproduces $H_L / L^2$ identically, proving $e_0 \ge \lambda_{\min}(H_{\mathrm{eff}})$.

### 1.2 Exact $SU(2)$, Pure-Integer $D_3 \times \mathbb{Z}_2$ Reduction, and `int64` Ozaki-Split Cholesky
1. **Exact $SU(2)$ reduction:** Because $N = 16$ is even and $H_{\mathrm{eff}}$ is $SU(2)$-invariant, every irreducible spin-$S$ multiplet ($S \in \{0, \dots, 8\}$) contains an $S_z = 0$ state, so $\lambda_{\min}(H_{\mathrm{eff}}|_{2^{16}}) = \lambda_{\min}(H_{\mathrm{eff}}|_{S_z = 0})$ ($\dim = \binom{16}{8} = 12{,}870$).
2. **Exact integer $D_3 \times \mathbb{Z}_2$ block-diagonalization:** Because $2\cos(2\pi m / 3) \in \{2, -1\}$, all 6 irreps ($A_1^\pm, A_2^\pm$ of dims $1{,}110, 1{,}035$, and the $\sigma = +1$ partners of $E^\pm$ of dim $2{,}145$) admit exact integer basis matrices $U_b \in \{-2, -1, 0, +1, +2\}^{12870 \times d_b}$ with block-diagonal integer Gram matrices $G_b = U_b^\top U_b$ ($1\times 1$ and $2\times 2$ blocks). `run.py` verifies all exact symmetry-character identities ($F U_b = \pm U_b$, $\sigma U_b = \pm U_b$, $R U_b = U_b$ for 1D irreps, $(R + R^{-1}) U_b = -U_b$ for $E^\pm$), strict positive-definiteness of every Gram block with exact lower bound $\lambda_{\min}(G_b) \ge g_{\min,b}$, and completeness $\sum_b \mathrm{mult}_b d_b = 12{,}870$.
3. **Exact `int64` Ozaki-split Cholesky (with self-guarding overflow checks):** For $D_H = 16 Q = 640{,}000$, $\mu_{\mathrm{int}} = -371{,}034$, and $C_1 = 2^{14} = 16{,}384$, each shifted integer block $A_b = H_b - \mu_{\mathrm{int}} G_b$ is factored via an untrusted floating-point Cholesky proposal into an integer matrix $L_{\mathrm{int}}$, $L_{\mathrm{int}} L_{\mathrm{int}}^\top$ is computed bit-exactly via 3-slice 11-bit Ozaki splitting ($B_1 = 2^{11}$, using IEEE-754 binary64 partial products strictly inside the exact integer range $< 2^{53}$, with explicit Cauchy–Schwarz `int64` accumulation, residual-subtraction, and row-sum overflow guards enforced via fail-closed `RuntimeError` checks active even under `python3 -O`), and the exact integer residual $R_b = C_1^2 A_b - L_{\mathrm{int}} L_{\mathrm{int}}^\top$ certifies

$$e_0 \ge \min_b \frac{\mu_{\mathrm{int}} - \|R_b\|_\infty / (C_1^2 g_{\min,b})}{D_H} = -\frac{224104578444331}{386547056640000} \approx -0.5797601472 > -0.579761.$$

*Independent verification:* Independently audited and reproduced by an AI reviewer (ChatGPT, OpenAI) via a separate spin-exchange Hamiltonian assembly (`12,870 × 12,870`) and a compiled integer-only Gram-product checker across all 6 symmetry blocks (zero mismatched entries), reproducing the exact rational certificate $-\frac{224104578444331}{386547056640000}$ verbatim.

---

## 2. Exact-Integer Variational Upper Bound ($e_0 \le -0.490285$)
We evaluate an explicit finite open-boundary MPS $|\psi\rangle$ on the $6 \times 60$ ($360$-site) open parallelogram ($d = 2^6 = 64$, $\chi = 12$, integer tensor entries divided by $10^4$) in 100% exact Python `int` / `Fraction` arithmetic using bit-exact 2-limb Ozaki-split matrix products and the $SU(2)$-averaging / Pauli-twirl theorem, certifying $e_0 \le -0.490285$.

---

## 3. Runtime & Dependencies
`run.py` (~28 KB, zero `mpmath`, zero `scipy`, zero network) runs in ~16 seconds on 1 CPU core under `PYTHONDONTWRITEBYTECODE=1 python3 -I run.py` using only Python 3.12 standard library and NumPy.

---

## References
1. P. W. Anderson, "Limits on the energy of the antiferromagnetic ground state," *Physical Review*, vol. 83, no. 6, p. 1260, Sep. 1951 (DOI: `10.1103/PhysRev.83.1260`).
2. W. Zheng, J. O. Fjærestad, R. R. P. Singh, R. H. McKenzie, and R. Coldea, "Excitation spectra of the spin-1/2 triangular-lattice Heisenberg antiferromagnet," *Physical Review B*, vol. 74, no. 22, 224420, Dec. 2006 (DOI: `10.1103/PhysRevB.74.224420`; `arXiv:cond-mat/0608008`).
3. I. Kull, N. Schuch, B. Dive, and M. Navascués, "Lower bounds on ground-state energies of local Hamiltonians through the renormalization group," *Physical Review X*, vol. 14, no. 2, 021008, 2024 (DOI: `10.1103/PhysRevX.14.021008`; `arXiv:2212.03014`).
4. P. M. van den Broek, "Lower bounds for the ground state energy of spin systems," *Physics Letters A*, vol. 81, pp. 185–186, 1981, DOI `10.1016/0375-9601(81)90057-8`. *(Note: tighter unrefereed OMA lower bounds exist at $-0.574742$ (`#219327`) and $-0.5581065$ (`#224200`).)*

*AI-assistance disclosure: Developed and verified with AI coding assistance (Antigravity/Gemini) and independently audited and reproduced via a separate spin-exchange Hamiltonian builder and compiled integer-only Gram-product checker (ChatGPT/OpenAI); all orbit cancellations, symmetry identities, and exact rational bounds are deterministically verified by `run.py`.*
