# Split Weil Abelian Eightfold: Codimension-1 LCI Smoothing, Order-$t^2$ Bulk Cancellation & Higher-Dimensional Obstructions

Xavier Butler · 1 January 2027 · AI-assisted research notes

**Open problem.** The rational Hodge conjecture on a very general $\mathrm{SU}(4,4)$ split Weil abelian eightfold remains open. Nothing here claims an unconditional proof of the Hodge conjecture on abelian eightfolds. The scripts below verify finite linear-algebraic, PDE-jet, theta-ideal, and arithmetic identities; turning bulk order-$t^2$ cancellation into a global algebraic deformation requires resolving the codimension-$\ge 2$ multiple-crossing strata and higher-multiplicity ramified covers.

---

**[Fifteen smooth parameters](bundles/E8_PRYM.md).** A paired degeneration gives a split Gaussian Weil hypersurface with invertible conormal. Its passage through the marked product is unknown. At that product [three Prym markings](bundles/MIXED.md) give a simultaneous second-order lift. The [one-arc criterion](bundles/UNIFORM.md) isolates the remaining generation bound.

**[Cyclic Pryms through the Gaussian point](bundles/PRYM.md).** The period rank is eleven at the centre and twelve nearby. [One rank-eight bundle on a reduced union](bundles/DESCENT.md) realizes all sixteen first-order directions across two markings. For each finite order, another reduced construction covers the full jet. Neither statement provides a smooth sixteen-parameter family.

**[Quadratic theta equations on the 64 graphs](theta_jets/README.md).** The degree-three simultaneous first-order kernel has dimension nine, with opposite restriction of rank one. In degree five, replacing the separating equation gives a common quadratic section jet for all 16 directions and 136 direction pairs on open parts of the graphs. The six-dimensional central base loci and the unresolved hybrid and coordinate strata still prevent a global smoothing argument.

**[Simple rank-eight bundles and period restrictions](bundles/README.md).** Trivial determinant and a nonzero Euler difference are attainable on the central product. Recovering the line summands from a lift limits these bundles to four period directions in one integral model and zero in the other. The local fourfold curvature calculation below alone gives no global eightfold bundle.

**[Scaled four-corner calculation](bundles/SCALED.md).** The full exponential trace constraints balance as free tensors. The [new nonsplit realization](bundles/NONSPLIT.md) exhibits many arrows with insufficient composition image, and equality in the curvature bound prevents polystability for the coefficient-four character.

**[Connected gluing](bundles/CONNECTED.md).** All corner traces can be matched on the four-edge graph. Individual line equations still exclude every mixed quadratic direction on the rank-80 presentation. A [fourfold curvature bound](bundles/CURVATURE.md) excludes semistable realizations at the tested normalization.

**[Opposite-phase matching](bundles/MATCHING.md).** The two primitive trace projections can be hit simultaneously. The full mixed obstruction persists. With positive discriminants on all factors and invariant total character carrying a nonzero Weil component, every successful gluing of four corners must connect them all at the tested order.

**[Eight moving directions](bundles/EIGHT.md).** A relative cycle and vector-bundle argument using Markman's fourfold result attains the block disk with a simple bundle. Its tangent image is exactly eight-dimensional. The construction allows a multiple of the Weil class and an additional polar term.

**[Fourfold products and extensions](bundles/GLUING.md).** The phase sum gives both Weil directions. Sixteen nonzero extension classes connect thirteen summands into a simple rank-1153 bundle, but the constructed bundle has fixed period. The [mixed obstruction](bundles/YONEDA.md) rules out the eight off-block directions for the specified shared-factor diagram. For filtered products of mutually Hom-orthogonal simple factors the restriction persists over every Artin base.

[RoyceKB0](https://github.com/RoyceKB0) contributed the [exact Gaussian-rational port, symbolic identities and tests](https://github.com/RoyceKB0/hodge-for-programmers/tree/2a0f89d76e0de83e98658529931250fb11b08f53/tasks/03-w8-exact-qi). This integration keeps the newer theta and bundle calculations and checks the graph normalization by direct restriction.

## Summary of Verified Results

### 1. Three-Tier Codimension-1 LCI Weil Cycle on $A_0 = E_i^8$ ([verify_eightfold_lci.py](verify_eightfold_lci.py))
On the split product $A_0 = E_i^8 = (E_i^4)^2$ with $\mathbb{Q}(i)$-action $J = \mathrm{diag}(i,i,i,i,-i,-i,-i,-i)$, consider the 262-component effective 4-cycle
$$W_8^{\mathrm{LCI}} = \underbrace{\sum_{\det M = 1} S_M}_{64\text{ diagonal graphs (wt }1\text{)}} + 4\underbrace{\sum H^{(2)}}_{192\text{ hybrid 4-tori (wt }4\text{)}} + 64\underbrace{\sum E_{p_1 p_2}}_{6\text{ coord 4-tori (wt }64\text{)}}.$$
- **Exact cohomology class:** In the 70-dimensional basis of $\Lambda^4(\mathbb{C}^8)$, $[W_8^{\mathrm{LCI}}] = 64 H + 64 R_{\rm mat}$, with $H = \Theta^4/24$ and $R_{\rm mat}$ the symmetric pair of off-diagonal units. The [integral diagonal slices](bundles/README.md) give $\Delta(W_8^{\mathrm{LCI}}) = 128 \times 1152 = 147{,}456 \ne 0$.
- **Exact first-order LCI equations across all 16 $\mathrm{SU}(4,4)$ basis directions:** Across all 262 abelian 4-fold types, there are **3,264** codimension-1 (abelian-threefold) LCI intersections (`768` Tier 0–1, `2,112` Tier 1–1, `384` Tier 1–2) and **4,192** complex normal-bundle obstruction equations over $\mathbb{Q}(i)$.
  - At the **exact Weil weights `(1, 4, 64)`**, all 4,192 equations vanish identically over $\mathbb{Q}(i)$ across all 16 standard basis matrices $E_{p,q} \in M_4(\mathbb{Z}[i])$ (hence every $B \in M_4(\mathbb{C})$ by $\mathbb{C}$-linearity):
    - All 4 diagonal $E_{p,p}$: $\mathrm{ob}_1 = 0$ identically (`0` nonzero residues).
    - All 12 off-diagonal $E_{p,q}$: exact residual $= 0$ in $\mathbb{Q}(i)^{4192}$ (rank `2,592`), with unique Hermitian minimal-norm solution $\rho_{\min} \in \mathbb{Z}[i]^{3264}$ satisfying $|\rho|^2 = 1$ on `128` `(0,1)` edges and `256` `(1,1)` edges, and $|\rho|^2 = 16$ ($|\rho| = 4$) on `64` `(1,2)` edges.
    - Projective weight uniqueness: the joint 24-column Tier-1 $\oplus$ Tier-2 cokernel matrix across all 12 off-diagonal $E_{p,q}$ has full $\mathbb{Q}(i)$-rank `24`, locking $(w_0 : w_1 : w_2) = (1 : 4 : 64)$.
  - At **wrong weights `(1, 2, 16)`**, all 12 off-diagonal $E_{p,q}$ are obstructed (exact cokernel rank `12/12`; every non-diagonal $B \in M_4(\mathbb{C})$ fails).
  - Subtype ablation proves all `576` `11_same_pq` edges are redundant (`16/16` solvable with exact residual `0`), whereas both `11_same_p` and `11_same_q` are indispensable (cokernel rank `12/12` if dropped).

### 2. Universal Order-$t^2$ Bulk PDE Cancellation, Odd-Spin Double Cover & Universal GCD-48 Law ([verify_order2_and_spin.py](verify_order2_and_spin.py))
- **Exact nonlinear complexity PDE:** On the exact polarized Weil family $Z_t = z + t\,S(B)\,\bar z$ ($S(B) = \bigl(\begin{smallmatrix}0 & B \\ B^T & 0\end{smallmatrix}\bigr)$, exact for all $|t| < \|B\|^{-1}$), any smooth component $S_\alpha$ satisfies
  $$\text{Order }t^1:\quad \bar\partial W = -S_{nb}, \qquad \text{Order }t^2:\quad \bar\partial V = (\partial W)\,S_{bb} - S_{nn}\,\overline{\partial W}.$$
- **Universal bulk intersection-shift cancellation:** Using the exact doubly-periodic Weierstrass function $\tilde\zeta(w) = \zeta(w) - \pi\bar w$, the anti-meromorphic term $-S_{nn}\overline{\partial W}$ is absorbed identically by $Z_t$, and the holomorphic double-pole term $(\partial W)S_{bb}$ cancels identically (exact residual `0` in $\mathbb{Q}(i)$ and $\mathbb{Z}[B,\wp,t]/(t^4)$) on both Tier-0 $S_I$ and all `4,224` active Tier-1 $H^{(2)}$ pole incidences across all 16 $\mathrm{SU}(4,4)$ basis directions when each pole locus $\{f_k = 0\}$ is shifted to $\{f_k = t\,\delta_k^{\mathrm{reg}}\}$ (plus the modular deformation of $E_i$ along diagonal entries).
- **4D odd-spin ramified double cover & global $2\Theta/\wp'$ geometry:** On $E_i^4$, $|\ker(1-i)| = 2 < 4 = w_E$ forces multiplicity 2 on the two translates of $E_{02}$. Among all 16 square roots $\mathcal{L}_\chi^{\otimes 2} \cong \mathcal{O}(B_{02})$, the unique odd-spin characteristic $\chi_{\mathrm{spin}} = ((\tfrac12,\tfrac12),(\tfrac12,\tfrac12))$ admits a unique (`nulldim = 1` over $\mathbb{Q}(i)$) compatible pair $(h_1, h_3)$ factorizing in closed form via $e_A(z) = \theta_{11}(z)\theta_{11}(z-\frac{1+i}{2})$, $e_B(z) = \theta_{11}(z-\frac12)\theta_{11}(z-\frac{i}{2})$. Globally, all components of $W_{\min}^+$ lie in $\{Z_0 Z_1 = Z_2 Z_3\}$ and all 262 components of $W_8^{\mathrm{LCI}}$ lie in $\{W_0 W_1 W_2 W_3 = Z_0 Z_1 Z_2 Z_3\}$ over $\mathbb{Q}(i)$; $H^0(\mathcal{O}(2\Theta))$ does not separate $\det M = \pm 1$, while $\prod \wp'(z_{4+j}) = \pm\prod \wp'(z_j)$ separates them cleanly.
- **Universal GCD-48 arithmetic identity:** For the slice-difference functional $\Delta_{a,b}(E) = (a^2+b^2)^4\chi(j_{1,0}^*E) - \chi(j_{a,b}^*E)$ on $A_0 = E_i^8$, in the [rotation basis](bundles/README.md), we verify symbolically in $\mathbb{Z}[i][a,b]$ over all $(a,b) \in \mathbb{Z}^2$:
  $$\Delta_{a,b}(H) = 0, \qquad \Delta_{a,b}(R) = 32\,[ab(a^2-b^2)]^2 \equiv 0 \pmod{1152}, \qquad \Delta_{a,b}(I) = -8\,ab(a^2-b^2)(a^4-6a^2b^2+b^4) \equiv 0 \pmod{48},$$
  establishing `48` as the universal sharp GCD over all integer slices $(a,b)\in\mathbb{Z}^2$, with minimum positive value attained exactly at the signed permutations of $(2,1)$.

### 3. Higher-Dimensional Obstruction Walls & Non-Abelian $\mathrm{Sp}(2)$ Rank Threshold ([verify_higher_dim_obstructions.py](verify_higher_dim_obstructions.py))
- **Rank-0 semiregularity ceiling:** On fourfolds, a simple rank-zero coherent sheaf with $c_1=0$ on a fourfold with trivial canonical class and $\mathrm{ch}_2(E) = \alpha$ satisfies $\mathrm{ext}^2(E,E) \ge \int_X \alpha^2 - 2$, overtaking $h^{1,3} + h^{2,4}$ (`21` on $X_4$, `22` on $A_4$, `42` on $K3\times K3$, `426` on $X_6$) quadratically under scaling $\alpha \mapsto m\alpha$.
- **AM–GM Cayley–Bacharach overdetermination:** Cutting codimension-2 cycles down to points gives $\text{eqs}/\text{DOF} \ge (n^n/n! - 1)/n$, which is `< 1` only for surfaces ($n=2$: `1/2 = 0.50`) and strictly overdetermined for $n \ge 3$ ($n=3$: `7/6 ≈ 1.17`; $n=4$: `29/12 ≈ 2.42`).
- **Pointwise curvature test.** For a traceless matrix of size two or three over the commutative ring of even forms, $2\,\mathrm{Tr}(M^4)=\mathrm{Tr}(M^2)^2$. The defining block padded by zeros therefore satisfies $\mathrm{ch}_4=\mathrm{ch}_2^2/12$. The sign conclusion needs $\mathrm{ch}_2^2\ge 0$. The calculation for the explicit $\mathfrak{sp}(2)$ block in rank four gives $\mathrm{ch}_2^2=3/40$ and $8\mathrm{ch}_4=-1/20$. Padding it to rank $r$ gives $(6-r)/80$ for the endomorphism Euler density. For the indicated split, the pairing of the unnormalized $\mathrm{ch}_2$ tensor with the real Weil form is $4$. This is a local tensor computation.

---

## Remaining Open Hurdles

1. **Multiple-crossing strata gluing (codim $\ge 2$):** Away from higher-codimension crossings, the bulk order-$t^2$ PDE cancels identically, but at multiple-crossing strata (the quadruple points on $E_i^4$ and the quartic cone $\{W_0 W_1 W_2 W_3 = Z_0 Z_1 Z_2 Z_3\}$ on $E_i^8$), shifted Weierstrass poles collide and require a global algebraic local smoothing model.
2. **Higher-multiplicity ramified covers:** On $E_i^8$, Tier-1 hybrids ($w_1 = 4$, $|\ker(1-i)| = 2$ translates) mirror the 4D multiplicity-2 double cover, while Tier-2 coordinate 4-tori ($w_2 = 64$, $|\ker(1-i)|^2 = 4$ translates) carry multiplicity `16` per translate and need an explicit compatible ramified cover.

---

## Reproduction

The three top-level verifiers run on Python 3.12+ with the standard library. The two numerical theta checks require NumPy from [their own requirements](theta_jets/requirements.txt). Keep assertions enabled.

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 verify_eightfold_lci.py
python3 verify_order2_and_spin.py
python3 verify_higher_dim_obstructions.py
sh bundles/replay.sh
sh theta_jets/replay.sh
```
