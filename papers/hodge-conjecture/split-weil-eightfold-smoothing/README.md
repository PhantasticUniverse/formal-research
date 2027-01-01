# Split Weil Abelian Eightfold: Codimension-1 LCI Smoothing, Order-$t^2$ Bulk Cancellation & Higher-Dimensional Obstructions

Xavier Butler · 1 January 2027 · AI-assisted research notes

**Open problem.** The rational Hodge conjecture on a very general $\mathrm{SU}(4,4)$ split Weil abelian eightfold remains open. Nothing here claims an unconditional proof of the Hodge conjecture on abelian eightfolds. The scripts below verify finite linear-algebraic, PDE-jet, theta-ideal, and arithmetic identities; turning bulk order-$t^2$ cancellation into a global algebraic deformation requires resolving the codimension-$\ge 2$ multiple-crossing strata and higher-multiplicity ramified covers.

---

**[Quadratic theta equations on the 64 graphs](theta_jets/README.md).** The degree-three simultaneous first-order kernel has dimension nine, with opposite restriction of rank one. In degree five, replacing the separating equation gives a common quadratic section jet for all 16 directions and 136 direction pairs on open parts of the graphs. The six-dimensional central base loci and the unresolved hybrid and coordinate strata still prevent a global smoothing argument.

**[Simple rank-eight bundles and period restrictions](bundles/README.md).** Trivial determinant and a nonzero Euler difference are attainable on the central product. Recovering the line summands from a lift limits these bundles to four period directions in one integral model and zero in the other. The local fourfold curvature calculation below alone gives no global eightfold bundle.

## Summary of Verified Results

### 1. Three-Tier Codimension-1 LCI Weil Cycle on $A_0 = E_i^8$ ([verify_eightfold_lci.py](verify_eightfold_lci.py))
On the split product $A_0 = E_i^8 = (E_i^4)^2$ with $\mathbb{Q}(i)$-action $J = \mathop{\mathrm{diag}}\nolimits(i,i,i,i,-i,-i,-i,-i)$, consider the 262-component effective 4-cycle
$$W_8^{\mathrm{LCI}} = \underbrace{\sum_{\det M = 1} S_M}_{64\text{ diagonal graphs (wt }1\text{)}} + 4\underbrace{\sum H^{(2)}}_{192\text{ hybrid 4-tori (wt }4\text{)}} + 64\underbrace{\sum E_{p_1 p_2}}_{6\text{ coord 4-tori (wt }64\text{)}}.$$
- **Exact cohomology class:** In the 70-dimensional basis of $\Lambda^4(\mathbb{C}^8)$, $[W_8^{\mathrm{LCI}}] = 64 H + 64 R_{\rm mat}$, with $H = \Theta^4/24$ and $R_{\rm mat}$ the symmetric pair of off-diagonal units. The [integral diagonal slices](bundles/README.md) give $\Delta(W_8^{\mathrm{LCI}}) = 128 \times 1152 = 147{,}456 \ne 0$.
- **Exact first-order LCI smoothing across all 16 $\mathrm{SU}(4,4)$ directions:** Across all 262 abelian 4-fold types, there are **3,264** codimension-1 (abelian-threefold) LCI intersections (`768` Tier 0–1, `2,112` Tier 1–1, `384` Tier 1–2) and **4,192** complex normal-bundle obstruction equations.
  - At the **exact Weil weights `(1, 4, 64)`**, all 4,192 equations collapse to machine zero across every direction of the 16-dimensional $\mathrm{SU}(4,4)$ tangent space:
    - Diagonal $b_{00}=1$: $\|\mathrm{ob}_1\| = 0$, residual $\approx 5.0 \times 10^{-15}$ (`0` nonzero residues).
    - Off-diagonal $b_{01}=1$: $\|\mathrm{ob}_1\| = 137.870 \to$ residual $\approx 5.7 \times 10^{-13}$, with pure Gaussian-integer minimal-norm residues ($|\rho| = 1$ on `128` `(0,1)` edges and `256` `(1,1)` edges; $|\rho| = 4$ on `64` `(1,2)` edges).
    - Generic 16-dim $B \in M_4(\mathbb{C})$: $\|\mathrm{ob}_1\| = 751.302 \to$ residual $\approx 2.9 \times 10^{-12}$.
  - At **wrong weights `(1, 2, 16)`**, the system fails hard (`6.727` on $b_{01}$, `36.658` on generic 16-dim $B$).
  - Subtype ablation proves all `576` `11_same_pq` edges are redundant (`~2.9e-12` without them), whereas both `11_same_p` and `11_same_q` are indispensable (`> 120` residual if dropped).

### 2. Universal Order-$t^2$ Bulk PDE Cancellation, Odd-Spin Double Cover & Universal GCD-48 Law ([verify_order2_and_spin.py](verify_order2_and_spin.py))
- **Exact nonlinear complexity PDE:** On the exact polarized Weil family $Z_t = z + t\,S(B)\,\bar z$ ($S(B) = \bigl(\begin{smallmatrix}0 & B \\ B^T & 0\end{smallmatrix}\bigr)$, exact for all $|t| < \|B\|^{-1}$), any smooth component $S_\alpha$ satisfies
  $$\text{Order }t^1:\quad \bar\partial W = -S_{nb}, \qquad \text{Order }t^2:\quad \bar\partial V = (\partial W)\,S_{bb} - S_{nn}\,\overline{\partial W}.$$
- **Universal bulk intersection-shift cancellation:** Using the exact doubly-periodic Weierstrass function $\tilde\zeta(w) = \zeta(w) - \pi\bar w$, the anti-meromorphic term $-S_{nn}\overline{\partial W}$ is absorbed identically by $Z_t$, and the holomorphic double-pole term $(\partial W)S_{bb}$ cancels identically (residual $\le 10^{-14}$) on both Tier-0 $S_I$ and Tier-1 hybrids $H^{(2)}$ across all 16 $\mathrm{SU}(4,4)$ directions when each pole locus $\{f_k = 0\}$ is shifted to the exact first-order deformed intersection $\{f_k = t\,\delta_k^{\mathrm{reg}}\}$ (plus the modular deformation of $E_i$ along diagonal entries).
- **4D odd-spin ramified double cover & global $2\Theta/\wp'$ geometry:** On $E_i^4$, $|\ker(1-i)| = 2 < 4 = w_E$ forces multiplicity 2 on the two translates of $E_{02}$. Among all 16 square roots $\mathcal{L}_\chi^{\otimes 2} \cong \mathcal{O}(B_{02})$, the unique odd-spin characteristic $\chi_{\mathrm{spin}} = ((\tfrac12,\tfrac12),(\tfrac12,\tfrac12))$ admits a unique (`nulldim = 1`) compatible pair $(h_1, h_3)$ factorizing in closed form via $e_A(z) = \theta_{11}(z)\theta_{11}(z-\frac{1+i}{2})$, $e_B(z) = \theta_{11}(z-\frac12)\theta_{11}(z-\frac{i}{2})$. Globally, all components of $W_{\min}^+$ lie in the quadric cone $\{Z_0 Z_1 = Z_2 Z_3\}$ and all 262 components of $W_8^{\mathrm{LCI}}$ lie in the quartic cone $\{W_0 W_1 W_2 W_3 = Z_0 Z_1 Z_2 Z_3\}$; $H^0(\mathcal{O}(2\Theta))$ does not separate $\det M = \pm 1$, while $\prod \wp'(z_{4+j}) = \pm\prod \wp'(z_j)$ separates them cleanly.
- **Universal GCD-48 arithmetic identity:** For the slice-difference functional $\Delta_{a,b}(E) = (a^2+b^2)^4\chi(j_{1,0}^*E) - \chi(j_{a,b}^*E)$ on $A_0 = E_i^8$, in the rotation basis of [the slice calculation](bundles/README.md), we have for all $(a,b) \in \mathbb{Z}^2$:
  $$\Delta_{a,b}(H) = 0, \qquad \Delta_{a,b}(R) = 32\,[ab(a^2-b^2)]^2 \equiv 0 \pmod{1152}, \qquad \Delta_{a,b}(I) = -8\,ab(a^2-b^2)(a^4-6a^2b^2+b^4) \equiv 0 \pmod{48},$$
  establishing `48` as the universal sharp GCD over all integer slices $(a,b)\in\mathbb{Z}^2$, attained at $(2,1)$.

### 3. Higher-Dimensional Obstruction Walls & Non-Abelian $\mathrm{Sp}(2)$ Rank Threshold ([verify_higher_dim_obstructions.py](verify_higher_dim_obstructions.py))
- **Rank-0 semiregularity ceiling:** On fourfolds, any simple rank-0 object with $\mathop{\mathrm{ch}}\nolimits_2(E) = \alpha$ satisfies $\mathop{\mathrm{ext}}\nolimits^2(E,E) \ge \int_X \alpha^2 - 2$, overtaking $h^{1,3} + h^{2,4}$ quadratically under scaling $\alpha \mapsto m\alpha$.
- **AM–GM Cayley–Bacharach overdetermination:** Cutting codimension-2 cycles down to points gives $\text{eqs}/\text{DOF} \ge (n^n/n! - 1)/n$, which is `< 1` only for surfaces ($n=2$: `0.50`) and strictly overdetermined for $n \ge 3$ ($n=3$: `1.17`; $n=4$: `2.42`).
- **Non-abelian $\mathfrak{sp}(2)\otimes\mathfrak{su}(r)$ spinor-instanton threshold:** On flat fourfolds, commuting curvatures and ranks $r \in \{2, 3\}$ are algebraically locked to $\mathop{\mathrm{ch}}\nolimits_4 \ge 0$; negative $\mathop{\mathrm{ch}}\nolimits_4$ first opens at $r = 4$ via the tautological $\mathfrak{sp}(2) \hookrightarrow \mathfrak{su}(4)$ spinor instanton ($\mathop{\mathrm{ch}}\nolimits_2^2 = 0.075$, $2r\mathop{\mathrm{ch}}\nolimits_4 = -0.050$), hits exact criticality $\chi = 0$ at $r = 6$, and admits strictly negative $\chi < 0$ at $r \ge 7$ (verified at $r = 8$).

---

## Remaining Open Hurdles

1. **Multiple-crossing strata gluing (codim $\ge 2$):** Away from higher-codimension crossings, the bulk order-$t^2$ PDE cancels identically, but at multiple-crossing strata (the quadruple points on $E_i^4$ and the quartic cone $\{W_0 W_1 W_2 W_3 = Z_0 Z_1 Z_2 Z_3\}$ on $E_i^8$), shifted Weierstrass poles collide and require a global algebraic local smoothing model.
2. **Higher-multiplicity ramified covers:** On $E_i^8$, Tier-1 hybrids ($w_1 = 4$, $|\ker(1-i)| = 2$ translates) mirror the 4D multiplicity-2 double cover, while Tier-2 coordinate 4-tori ($w_2 = 64$, $|\ker(1-i)|^2 = 4$ translates) carry multiplicity `16` per translate and need an explicit compatible ramified cover.

---

## Reproduction

Requires Python 3.10+ and NumPy (`requirements.txt`). All assertions pass cleanly:

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 verify_eightfold_lci.py
python3 verify_order2_and_spin.py
python3 verify_higher_dim_obstructions.py
sh bundles/replay.sh
sh theta_jets/replay.sh
```
