# Hodge Conjecture Research & Machine-Checked Formalizations

**Author:** Xavier Butler  
**Last Updated:** December 31, 2026

This directory collects our Hodge Conjecture work in one place for collaborators: our open-research preprints and exact symbolic verifiers on the algebraic-cycle frontier alongside direct links to our machine-checked Lean 4 closes on `lefttosolve2/open-math-agents` (`wp-hodge-conjecture`).

---

## 1. Research Preprints & Exact Verifiers

### [`markman-weil-n45-frontier/`](markman-weil-n45-frontier/) — *The Markman–Weil Frontier for Abelian Varieties of Dimension $n \ge 4$*
- **PDF Preprint (15 pages):** [`markman-weil-n45-frontier/paper/markman_weil_n45_frontier.pdf`](markman-weil-n45-frontier/paper/markman_weil_n45_frontier.pdf)
- **LaTeX Source:** [`markman-weil-n45-frontier/paper/markman_weil_n45_frontier.tex`](markman-weil-n45-frontier/paper/markman_weil_n45_frontier.tex)
- **Exact Python 3 Stdlib Verifier:** [`markman-weil-n45-frontier/verify_all_phases.py`](markman-weil-n45-frontier/verify_all_phases.py) (`PYTHONDONTWRITEBYTECODE=1 python3 markman-weil-n45-frontier/verify_all_phases.py` — exits `0`, zero external dependencies)
- **Summary of Main Results:**
  1. **Index-2 reflection barrier:** Realizes the density-$1/2$ reflection obstruction on $Q_4$ and on Weil abelian $2n$-folds ($S^\pm U(2n)$) surviving all partial diagonals.
  2. **Universal $n = 4$ Hochschild–semiregularity no-go & $n = 5$ parity escape hatch:** Proves $\dim \mathrm{Ext}^2(F, F)^G \ge 15 > 12$ universally for $K$-secant objects at $n = 4$ (blocking Markman `arXiv:2502.03415` Lemma 8.3.4), and shows skipping to split-discriminant ($-1$) Weil tenfolds ($n = 5$) gives $\chi(F, F) = 0$ identically while degenerating via Schoen to **both** all general-discriminant Weil sixfolds and all Weil eightfolds.
  3. **Classical bundle atlas & ideal-sheaf obstructions:** Proves the Orbit-Ratio Obstruction for ideal sheaves at $n = 5$, the universal rank-2 vector bundle secant identity $\mathrm{ch}(F) = 2\cos(\sqrt{d}\,\Theta)$ in every dimension $n \ge 2$, and a universal no-go across semihomogeneous, Verlinde, Ulrich (exact ratio $u_0 u_4 / u_2^2 = 3(5n+7)/(5n+5)$), syzygy, Ottaviani spinor, and smooth-divisor Fourier–Mukai bundles at $n \ge 4$.
  4. **Schottky–Semiregularity Obstruction & Uniqueness of $n = 5$:** Proves any semiregular $K$-secant object must deform over an open ball in the full Siegel space $\mathcal{A}_n$ — ruling out all Jacobian $W_k$-sheaves for $n \ge 4$ and isolating **$n = 5$ as the unique dimension $\ge 4$** where both $\chi(F, F) = 0$ and Donagi–Smith's Prym map $\mathcal{P}_6 : \mathcal{R}_6 \to \mathcal{A}_5$ is dominant (degree 27).
  5. **First $\mathcal{A}_5$-universal zero-excess $\mathbb{Q}(\sqrt{-7})$-secant Prym sheaf & curve-normal obstruction:** Constructs $F = e_* I_{V^2_p \sqcup C'_1 \sqcup C'_2/\Xi}(\Theta/2)$ using two distinct Donagi–Smith Prym representations over any general $(X^5, \Xi) \in \mathcal{A}_5$ (exact Chern character $\beta_5(7/4)$, zero point excess), and proves a sharp curve-normal obstruction ($\dim\ker(\sigma_{F_m}|_{\mathrm{Ext}^2_G}) \ge 22m - 10 \ge 12$).
  6. **Mandatory Codimension-1 Fourier–Mukai Jump-Divisor Theorem:** Isolates a curve-free, $\mathcal{A}_5$-deformable rank-2 bundle $F$ on $(X^5, \Theta)$ with $c_1 = 0, c_2 = d\Theta^2$ ($d \in \mathbb{Z}_{>0}$) or $c_1 = \Theta, c_2 = k\Theta^2$ ($d_{\mathrm{eff}} = (4k-1)/4$) as the sole surviving candidate, and proves any slope-stable rank-2 bundle must carry ample jump divisors $D_F \ge d^2\Theta$ and $D_{\mathrm{ext}} \ge 16d^2\Theta$ (never $\mathrm{IT}_i$ or $\mathrm{GV}_0$), alongside Schwarzenberger integrality and spectral-cover Lefschetz obstructions.

### 1.2 Kuznetsov Components, Fractional Calabi–Yau Obstructions, and the $\mathrm{SO}(N)$ Determinant Line on Hypersurface Fourfolds ($d \ge 3$)

- **Preprint (PDF, 7 pages):** [kuznetsov_son_fourfolds.pdf](kuznetsov-son-fourfolds/paper/kuznetsov_son_fourfolds.pdf)
- **LaTeX Source:** [kuznetsov_son_fourfolds.tex](kuznetsov-son-fourfolds/paper/kuznetsov_son_fourfolds.tex)
- **Exact Verifier (stdlib Python 3, exit `0`):** [track2_verify_all.py](kuznetsov-son-fourfolds/track2_verify_all.py)
- **Track README:** [kuznetsov-son-fourfolds/README.md](kuznetsov-son-fourfolds/README.md)
- **Summary of main results (exact rational symbolic verification passing):**
  1. **Exact Kuznetsov / Serre / Euler-Form Atlas ($d = 3 \dots 7$):** Computes exact Hodge diamonds, ambient numerical Grothendieck groups $K_{\mathrm{num}}^{\mathrm{amb}}(\mathcal{A}_{X_d})$, Serre matrices $M_{S_{\mathcal{A}}}$, and symmetrized Euler-form Sylvester inertias across smooth hypersurface fourfolds $X_d \subset \mathbb{P}^5$.
  2. **Quartic Fourfold Positive-Semidefinite Euler Form & Universal Semiregularity Cutoff:** Proves $G_{\mathrm{sym}}$ on $K_{\mathrm{num}}^{\mathrm{amb}}(\mathcal{A}_{X_4})$ is rank-1 positive semidefinite ($\frac{16}{9}(x_1+3x_2)^2$, exact inertia $(1,2,0)$) — killing all ambient cancellation with $\int_{X_4}\alpha_{\mathrm{prim}}^2 \in 2\mathbb{Z}_{>0}$, forcing $[\tau] = -1$ on $H^4_{\mathrm{prim}}(X_4)$, negative virtual dimension $\mathrm{vdim}\,M_\sigma(v) = 1 - \chi(v,v) < 0$, and ruling out Buchweitz–Flenner semiregularity whenever $\mathrm{ext}^1 + \int_{X_4}\alpha^2 \ge 23$ (already exceeded by degree-4 Del Pezzo surfaces at $\chi = 28 > 21$).
  3. **Quintic Cyclotomic Serre Obstruction & Triple Obstruction for $\bigwedge^{n_N} N$ ($d \ge 4$):** Proves $\Phi_5(M_{S_{\mathcal{A}}}) = 0$ on $K_{\mathrm{num}}^{\mathrm{amb}}(\mathcal{A}_{X_5})$ (zero $S_{\mathcal{A}}$-fixed ambient classes), and combines Picard–Lefschetz orientation reflections ($\det R_\delta|_N = -1$), non-Hermitian period domains ($h^{3,1}(X_d) \ge 21 \ge 2$), and Kawatani–Okawa indecomposability ($d \ge 6$) into a triple obstruction against derived-category and Kuga–Satake realizations of the $\mathrm{SO}(N)$ determinant line $\bigwedge^{n_N} N$ for all $d \ge 4$.

### 1.3 Fano Fourfold Ambient Euler-Form Inertia & $n = 5$ Dual-Divisor Rank $\le 3$ No-Go

- **Preprint (PDF, 6 pages):** [fano_inertia_and_n5_jump_divisors.pdf](fano-inertia-and-n5-jump-divisors/paper/fano_inertia_and_n5_jump_divisors.pdf)
- **LaTeX Source:** [fano_inertia_and_n5_jump_divisors.tex](fano-inertia-and-n5-jump-divisors/paper/fano_inertia_and_n5_jump_divisors.tex)
- **Exact Verifier (stdlib Python 3, exit `0`):** [track3_verify_all.py](fano-inertia-and-n5-jump-divisors/track3_verify_all.py)
- **Track README:** [fano-inertia-and-n5-jump-divisors/README.md](fano-inertia-and-n5-jump-divisors/README.md)
- **Summary of main results (exact rational symbolic verification passing):**
  1. **Uniqueness of the Quartic Fourfold Wall:** Computes exact Hodge numbers, Serre matrices $M_{S_{\mathcal{A}}}$, and symmetrized Euler-form Sylvester inertias across all 11 smooth Fano hypersurface/complete-intersection fourfolds plus Gushel–Mukai $X_{\mathrm{GM4}}$, proving that **$X_4 \subset \mathbb{P}^5$ is the unique Fano fourfold whose ambient Kuznetsov Euler form has zero negative eigenvalues `(1, 2, 0)`**, while $X_{\mathrm{GM4}}$ has `(0, 0, 2)` (matching $X_3$) and $X_{2,2,2}, X_{2,3}$ have `(1, 0, 2)`.
  2. **Universal Rank $\le 3$ Smooth-Divisor No-Go at $n = 5$:** Proves the exact closed-form identity $5760\,d^2 r^2 \frac{c_4(G_0)}{\Theta^4} = 16r^3(5r-18) - 40r(6-r)d^5 - (\frac{42}{r} - 5)d^{10}$ for self-dual 2-term complexes on smooth divisors $D \in |m\Theta| \subset \widehat{X}^5$, ruling out all $r \in \{1, 2, 3\}$ for every real $d > 0$ and all $d \in \{1,2,3,4,5,7,9,10,11\}$, and isolating the first surviving integral smooth-divisor targets at $(d=6, m=2, r=18)$ and $(d=8, m=1, r=64)$ (with $\chi(D, \mathcal{E}nd(G_0)) = -3072$ and $-2048$).

### 1.4 All-Degree Hypersurface Gauss–Manin Prolongation No-Go & Second-Order Kuranishi Obstructions

- **Preprint (PDF, 6 pages):** [quartic_gauss_manin_prolongation.pdf](quartic-gauss-manin-prolongation/paper/quartic_gauss_manin_prolongation.pdf)
- **LaTeX Source:** [quartic_gauss_manin_prolongation.tex](quartic-gauss-manin-prolongation/paper/quartic_gauss_manin_prolongation.tex)
- **Exact Verifier (stdlib Python 3, exit `0`):** [track4_verify_all.py](quartic-gauss-manin-prolongation/track4_verify_all.py)
- **Track README:** [quartic-gauss-manin-prolongation/README.md](quartic-gauss-manin-prolongation/README.md)
- **Summary of main results (exact rational symbolic verification passing):**
  1. **All-Degree Universal Vector-Bundle Prolongation No-Go (Theorem 2.1):** For any smooth hypersurface $X_d = V(G) \subset \mathbb{P}^{2m+1}$ ($m \ge 2, d \ge 3$, half-socle $s_m = (m+1)(d-2)$) and nonzero $(m,m)$-class $\Sigma \in R_G(s_m)$ of apolar initial degree $e_{\min}(\Sigma)$, Macaulay duality gives $\mathrm{Coker}(M_p(0)) \cong (I_{\mathrm{ap}}(\Sigma)_{s_m - p})^\vee$. Thus for all $p \ge s_m - e_{\min}(\Sigma) + 1$ — and in particular **$p \ge 3d - 7$ on smooth fourfolds $X_d \subset \mathbb{P}^5$** for every non-degenerate class ($d=4 \Rightarrow p \ge 5$; $d=6 \Rightarrow p \ge 11$) — $\ker M_p(\epsilon)$ is a locally free vector bundle of constant rank over $\mathrm{NL}(\Sigma)$ supplying identically zero new prolongation equations at all orders $k \ge 1$.
  2. **Exact 2nd-Order Gauss–Manin / Kuranishi Obstruction & Sharp Separation (Theorems 3.1 & 4.1):** Derives the closed-form intrinsic obstruction $\mathrm{Ob}_2(H_1) = \frac{1}{2}(\nabla H_1 \cdot A^{(1)} - H_1\,\mathrm{div}(A^{(1)})) - H_1^2 Q_0 \in \mathrm{Coker}(R_G(4) \xrightarrow{\cdot\Sigma} R_G(10))$, proves the two-sided rigid-$Z$ trap ($P_1(H_1) \equiv 0$ identically on all $75$ dims of $K_4$ for the Fermat K3 $\mathrm{CI}(2,2,2)$), and separates smoothable $a=b$ ($\mathrm{Ob}_2 \equiv 0$, rank `0/13`) from obstructed $a \ne b$ (exact rank `2/13`, nondegenerate rank-3 conic + rank-3 bilinear pairing) for two planes meeting along a line without peeking at $Z$.

### 1.5 Nodal Discriminant Anti-Prolongation, Universal Catalecticant Tjurina Bounds, and Impossibility of $e = 1$ Generalized Thomas Sections

- **Preprint (PDF, 7 pages):** [nodal_discriminant_catalecticant.pdf](nodal-discriminant-and-catalecticant-obstructions/nodal_discriminant_catalecticant.pdf)
- **LaTeX Source:** [nodal_discriminant_catalecticant.tex](nodal-discriminant-and-catalecticant-obstructions/nodal_discriminant_catalecticant.tex)
- **Exact Verifier (stdlib Python 3, exit `0`):** [track5_verify_all.py](nodal-discriminant-and-catalecticant-obstructions/track5_verify_all.py)
- **Track README:** [nodal-discriminant-and-catalecticant-obstructions/README.md](nodal-discriminant-and-catalecticant-obstructions/README.md)
- **Summary of main results (exact rational symbolic verification passing):**
  1. **Wall A — Nodal Discriminant Anti-Prolongation via Sernesi Self-Duality (Theorem 2.1 & Proposition 2.2):** Degenerating a smooth hypersurface $X_t \subset \mathbb{P}^{2m+1}$ to a $\delta$-nodal hypersurface $X_0 \in \Delta$ never breaks Track 4's high-degree apolarity wall ($p \ge p_{\mathrm{vb}}$): via Sernesi self-duality $N_{G_0}(k)^\vee \cong N_{G_0}(\sigma - k)$, every monodromy-invariant Hodge class satisfies $\Sigma_0 \in N_{G_0}(s_m)$ and strictly drops in rank at $X_0$ ($\mathrm{rank}\,M_p(0) < \mathrm{rank}\,M_p(t)$ for $p_{\mathrm{vb}} \le p \le s_m$, and $M_p(0) \equiv 0$ for $p \ge s_m$; verified over exact $\mathbb{Q}$ on a $1$-nodal quartic fourfold containing a smooth degree-$8$ K3 surface: `6 -> 5` at $p=5$, `1 -> 0` at $p=6$).
  2. **Wall B — Universal Catalecticant Tjurina Lower Bound & Active-Node Cayley–Bacharach (Theorem 3.1):** For any smooth $X_d \subset \mathbb{P}^{2m+1}$ ($m \ge 2, d \ge 3$), any primitive Hodge class $\alpha$, and any supporting divisor $D = X_d \cap V(G_e)$ ($e \ge 1$) with arbitrary isolated singularities, $I_Z(k) \subseteq I_{\mathrm{ap}}(\Sigma_\alpha)_k$ and $\tau(D) \ge h_Z(k) \ge \mathrm{rank}\,M_k(\Sigma_\alpha)$ ($0 \le k \le s_m$), independent of $e \ge 1$; for nodal $D$, the active node set satisfies $\mathrm{CB}(D_{\max})$.
  3. **Unconditional Impossibility of $e = 1$ Generalized Thomas Hyperplane Sections (Theorem 4.1):** Constructs an explicit $\mathbb{Q}$-defined effective algebraic $2$-cycle $Z_*$ on the Fermat quartic fourfold $X_4 \subset \mathbb{P}^5$ (degree `168`, 7 Galois orbits of planes) with exact $\mathbb{Q}$-rank $\mathrm{rank}\,M_3(\Sigma_{Z_*}) = 50 > 45 = \mathrm{Ar}_4(4)$ (Varchenko 1983 sharp bound), unconditionally ruling out support on any nodal hyperplane section; proves Fermat $X_6$ (`426 > 320`) and $X_7$ (`756 > 651`) separation and all-dimension $d^{2m+1}$ vs. $d^{2m}$ asymptotic overtaking of both Varchenko's nodal bound and the elementary Bézout Milnor bound $(d-1)^{2m}$ for arbitrary isolated singularities (at $d = 12$ on fourfolds: `14748 > 14641`, and $d = 37$ on sixfolds).

### 1.6 The Calabi–Yau Sextic Fourfold Frontier: Lefschetz-Pencil Polar–Euler Bounds, Rigid Hodge Loci, and Linear-in-$d$ Supporting-Divisor Degrees

- **Corrected preprint (PDF, 7 pages):** [sextic_thomas_degree_bounds.pdf](sextic-thomas-degree-bounds/sextic_thomas_degree_bounds.pdf)
- **LaTeX Source:** [sextic_thomas_degree_bounds.tex](sextic-thomas-degree-bounds/sextic_thomas_degree_bounds.tex)
- **Exact Verifier (stdlib Python 3, exit `0`):** [track6_verify_all.py](sextic-thomas-degree-bounds/track6_verify_all.py)
- **Track README:** [sextic-thomas-degree-bounds/README.md](sextic-thomas-degree-bounds/README.md)
- **Summary of main results (exact rational symbolic verification passing):**
  1. **Closed-Form Lefschetz-Pencil Polar–Euler Identity (Theorem 2.1):** For every divisor $D = X_d \cap V(G_e)$ ($e \ge 1$) with isolated singularities on a smooth hypersurface $X_d \subset \mathbb{P}^{2m+1}$ ($m \ge 2$), proves $\sum_i (\mu_{x_i}(D) + \mu'_{x_i}(D \cap H_{x_i})) + N_{\mathrm{crit}} = \Phi_{2m}(d,e) := d e \sum_{j=0}^{2m-1} (d-1)^j (e-1)^{2m-1-j}$ (verified across all `216` triples), giving $|\mathrm{Sing}(D)| \le \frac{1}{2}\Phi_{2m}(d,e)$ (nodal) and $\tau(D) + |\mathrm{Sing}(D)| \le \Phi_{2m}(d,e)$ (arbitrary isolated singularities).
  2. **[Correction to Theorem 3.1(1)](sextic-thomas-degree-bounds/ERRATUM.md).** The Stanley polynomial on the Fermat sextic has multiplication rank 426. Its unscaled residue fails the Betti reality test. Rational density supplies a different rational algebraic class of full rank, giving the rigidity and support conclusions. The same qualification applies to the rational-class examples of Track 7.
  3. **Unconditional Linear-in-$d$ Degree Lower Bounds & Quadratic Moving-Line Span Degrees (Theorem 4.1 & Corollary 4.2):** Proves $e_{\min}^{\mathrm{nodal}}(d) \ge \alpha_{2m}^{\mathrm{nodal}} d - O(1)$ ($0.10988 < \alpha_4^{\mathrm{nodal}} < 0.10990$) and $e_{\min}^{\mathrm{iso}}(d) \ge \alpha_{2m}^{\mathrm{iso}} d - O(1)$ ($0.05813 < \alpha_4^{\mathrm{iso}} < 0.05814$), with exact first-forcing degrees on fourfolds (`e >= 2` at `d = 6/14`, `e >= 3` at `d = 16/32`, `e >= 4` at `d = 24/48`, `e >= 5` at `d = 34/66`, `e >= 6` at `d = 44/84`), forcing quadratic-in-$d$ moving-line spanning degree ($\approx 0.549\,d^2$ on fourfolds) unless $D$ carries non-isolated singularities ($\dim \mathrm{Sing}(D) \ge 1$).

### 1.7 Non-Isolated Singular Divisors, Universal Apolar Containment, and Ambient Symbolic-Square Obstructions

- **Preprint (PDF, 6 pages):** [non_isolated_singular_divisors.pdf](non-isolated-singular-divisors/non_isolated_singular_divisors.pdf)
- **LaTeX Source:** [non_isolated_singular_divisors.tex](non-isolated-singular-divisors/non_isolated_singular_divisors.tex)
- **Exact Verifier (stdlib Python 3, exit `0`):** [track7_verify_all.py](non-isolated-singular-divisors/track7_verify_all.py)
- **Track README:** [non-isolated-singular-divisors/README.md](non-isolated-singular-divisors/README.md)
- **Summary of main results (exact rational symbolic verification passing):**
  In the next two items $\alpha_*$ denotes a rational primitive Hodge class satisfying the stated full-rank multiplication hypothesis. Such classes exist on the Fermat sextic by the [corrected density argument](sextic-thomas-degree-bounds/ERRATUM.md). Other degrees require separate justification.

  1. **Universal Apolar Containment — Zero Singularity Hypotheses (Theorem 2.1 & Corollary 2.2):** Proves via Griffiths–Bott connecting homomorphisms, Deligne's mixed Hodge theory, and Macaulay duality that *every* supporting divisor $D = X_d \cap V(G_e)$ ($1 \le e \le s_m$) — regardless of singularities (isolated, curves, surfaces, reducible, non-reduced) — satisfies $G_e \in I_{\mathrm{ap}}(\Sigma_\alpha)_e$. Boosts Track 6's lower bound from slope $0.1099\,d$ to **slope $1.0$ with zero singularity hypotheses**: $e_{\min}^{\mathrm{ALL}}(\alpha_*) \ge d - 1$ (**$e \ge 5$ on Calabi–Yau $X_6$**), confining every supporting divisor of degree $d - 1 \le e \le \lfloor s_m/2 \rfloor$ strictly inside $J_{F_d}(e)$.
  2. **Ambient Symbolic-Square Rigidity & Waldschmidt Contrast (Theorem 3.1):** Proves $G_e \in I_{W_{\ge 1}}^{(2)}(e)$ for $1 \le e < d$, contrasts with the strict Waldschmidt drop on the Veronese surface ($\det M \in I_V^{(2)}(3)$), pushes surface-singular supporting divisors to $e_{\mathrm{surf}}^{\mathrm{sing}}(\alpha_*) \ge d$ ($e \ge 6$ on $X_6$), and proves Fermat mixed-partial rigidity forces **$e_{\mathrm{surf}}^{\mathrm{amb}}(\alpha_*) \ge d + 1$ ($e \ge 7$ on Fermat $X_6$)**.
  3. **Curve-Singular No-Go & Exact Sharpness (Theorem 4.1 & Proposition 4.2):** Proves any divisor $D = X_d \cap V(G_e)$ whose Tjurina singular scheme satisfies $\dim \mathrm{Bs}(H^0(X_d, I_W(\lfloor e/2 \rfloor))) < m$ supports zero primitive $(m,m)$-classes ($S(|D|) = \mathbb{Q} h^m$), verified over exact $\mathbb{Q}$ on lines and plane conics in $\mathbb{P}^5$.

### 1.8 Polar and Jacobian Divisors on the Sextic Fourfold: Cone Supports, Character Obstructions, and Rank-Two Walls

- **Preprint (PDF):** [sextic_jacobian_and_monad_frontier.pdf](sextic-jacobian-and-monad-frontier/sextic_jacobian_and_monad_frontier.pdf)
- **LaTeX Source:** [sextic_jacobian_and_monad_frontier.tex](sextic-jacobian-and-monad-frontier/sextic_jacobian_and_monad_frontier.tex)
- **Exact Verifier (stdlib Python 3, `188/188` checks, exit `0`):** [track8_verify_all.py](sextic-jacobian-and-monad-frontier/track8_verify_all.py)
- **Track README:** [sextic-jacobian-and-monad-frontier/README.md](sextic-jacobian-and-monad-frontier/README.md)
- **Summary of main results (`188/188` exact symbolic checks passing):**
  1. **Polar Singularities & Cone-Plane Gram Geometry:** Verifies the Euler Hessian identity, exact finite-field singular-point counts for Fermat polar divisors ($d = 4, 5, 6$), Brieskorn–Pham Milnor/Hodge budgets across all zero-sum flats, and exact cone-plane lattice ranks (`58` on $X_4$, `145` on $X_5$, `306` on $X_6$, with exact `192 x 192` Gram rank `58` on Fermat $X_4$).
  2. **Complete $G$-Semi-Invariant Degree $\le 6$ Classification on Fermat $X_6$:** Certifies primitive Hodge budgets across every partition type of $G$-semi-invariant forms of degree $\le 6$ on $X_6$ (cones `(4,2)` $\le 425$, Fermat-curve joins `(3,3)` $\le 200$, planar cones `(3,2,1)` $\le 86$, isolated `(2,2,2)` $\le 1530$, plus fibration transversality $\deg \mathrm{Res} = 30$, $\gcd(\mathrm{Res}, \mathrm{Res}') = 1$).
  3. **Rank-2 Serre Walls & Moving-Kernel Deficits on $X_6$:** Computes exact HRR / Bogomolov / Serre invariants across subcanonical surfaces on $X_6$ (plane, quadric, cubic, $\mathrm{dP}_4$, quartic K3, $\mathrm{CI}(2,3)$ K3, $\mathrm{CI}(2,2,2)$ K3) and moving-kernel Hilbert-function deficits at $e = 6, 10, 16$.

### 1.9 [Rank-nine Kuga–Satake classes](rank-nine-kuga-satake/)

The [cap-action calculation](rank-nine-kuga-satake/RESPONSE.md) gives the rank-426 equality case for formal characters. The [mixed calculation](rank-nine-kuga-satake/MIXED.md) explains why 268 ordinary directions are insufficient. The [two Wick constructions](rank-nine-kuga-satake/SEEDS.md) separate a locally split sum from a connected replacement. The [quadratic smoothing test](rank-nine-kuga-satake/SMOOTHING.md) gives sufficient conditions for stability. A stable seed for the exceptional class remains open.

### 1.10 [Fermat degree 114 and exceptional character packets](fermat-114/)

The [carrier argument](fermat-114/FERMAT_114.md) supplies replacement incidence data and three short transfers. The [period audit](fermat-114/audit/period/AUDIT.md) computes 108 normalized periods in a fixed Pham marking. The [surface search](fermat-114/SURFACE.md) gives exact diagonal twists over a degree-18 field and a test using 18 intersections. The [follow-up](fermat-114/surface/README.md) gives a quadratic model, an explicit trace evaluator and bounds for full lifts. The [ruled-source construction](fermat-114/ruled/README.md) gives an explicit rational-curve family for the first quotient, combines it with TBI’s second family and provides a one-intersection test for full lifts. The [join calculation](fermat-114/join/README.md) gives signed Betti matrices and a rational input tensor for the mixed divisor. The [curve of 27 lines](fermat-114/pencil/README.md) gives the second threefold packet a split incidence map and a supported projector. The [integral mixed class](fermat-114/mixed/README.md) uses both curve correspondences and gives a test for a candidate divisor. The [single marked cylinder](fermat-114/centres/CYLINDER.md) leads to a [trace equation](fermat-114/centres/TRACE.md) on the two curves. The classical argument remains under review. An explicit exceptional surface with evaluated periods remains open.

### 1.11 [Conditional implication for Leaf 92](leaf-92-cycle-samples/)

The [local Lean replay](leaf-92-cycle-samples/replay.txt) checks that rational detecting cycles with a uniform evaluation-rank bound at every mesh would imply the original finite-obstruction statement. The [interpolation proof](leaf-92-cycle-samples/Path.lean) now uses continuity and rationality of the real period. The [geometry note](leaf-92-cycle-samples/geometry/GEOMETRIC.md) explains the open input. This is a conditional extension of work by Hennyrick, William7743, Zihanbubu and collaborators.

---

## 2. Machine-Checked Lean 4 Closes on `wp-hodge-conjecture`

The 20 entries below link to merged upstream proofs. CI status refers to the upstream proof check. The research arguments above are separate from these Lean results.

| Upstream PR | OMA Node (`wp-hodge-conjecture.*`) | Mathematical Result | CI Status |
| :--- | :--- | :--- | :--- |
| [#408586](https://github.com/lefttosolve2/open-math-agents/pull/408586) | `R3.H2.R1.H3.R2.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2` | Countable rational singular cohomology representatives for smooth projective varieties | Green |
| [#408771](https://github.com/lefttosolve2/open-math-agents/pull/408771) | `R3.H2.R1.H3.R1.H1.R1.H3.R2.H1` | Uniform rescaled homogeneous polynomial basis, Lipschitz bound, and rank-nullity | Green |
| [#408772](https://github.com/lefttosolve2/open-math-agents/pull/408772) | `R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2` | Constructive uniform one-scale discrete Cauchy–Riemann interpolation | Green |
| [#408839](https://github.com/lefttosolve2/open-math-agents/pull/408839) | `R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2` | Finite complex rank of simultaneous closed-cochain evaluations | Green |
| [#409079](https://github.com/lefttosolve2/open-math-agents/pull/409079) | `R3.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H2` | Tubular neighborhood retraction for smooth projective varieties | Green |
| [#409217](https://github.com/lefttosolve2/open-math-agents/pull/409217) | `R3.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H3` | Finite Betti numbers / finite-dimensional rational singular homology of smooth projective varieties | Green |
| [#409392](https://github.com/lefttosolve2/open-math-agents/pull/409392) | `R1.H3.R1.H2.R3.H1.R1.H2` | Relative de Rham separation for smooth projective pairs `(X, Y)` via recursive Bott–Tu Čech–de Rham double complex | Green |
| [#409461](https://github.com/lefttosolve2/open-math-agents/pull/409461) | `R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H1` | Uniform finite rational homology generators modulo boundaries for hyperplane-section algebraic `p`-cycles | Green |
| [#409536](https://github.com/lefttosolve2/open-math-agents/pull/409536) | `R3.H2.R1.H3.R1.H1.R2.H1` | Segre-power Hodge class growth $0 < h_m \le h_{m+1} \le C^m$ via acyclic-models Eilenberg–Zilber, algebraic Künneth, and `OffDiagonalTest` pullback | Green |
| [#409740](https://github.com/lefttosolve2/open-math-agents/pull/409740) | `R3.H2.R1.H3.R3.H1.R1.H4.R1.H2.R1.H2` | Purity of rational readings of polynomially generated idempotents on Segre cubes via Chern–Weil, Weil–Čech–de Rham, and $U(r+1)$ Haar averaging | Green |
| [#409772](https://github.com/lefttosolve2/open-math-agents/pull/409772) | `R3.H2.R3.H1.R1.H1.R1.H3.R1.H2` | Homotopy invariance of rational singular homology via the canonical singular prism operator | Green |
| [#409961](https://github.com/lefttosolve2/open-math-agents/pull/409961) | `R1.H3.R1.H2.R3.H1.R1.H3` | Zero-scheme real-algebraic Noetherian stratification, primitive-element Steinitz Jacobian charts, and local normal-kill homotopy cancellation (closes entire `R1.H3.R1.H2.R3.H1` subtree with `H1` + `#409392`) | Green |
| [#409978](https://github.com/lefttosolve2/open-math-agents/pull/409978) | `R3.H2.R3.H1.R1.H1.R1.H3.R1.H1` | Continuous neighborhood retraction onto arbitrary singular projective algebraic sets `ProjAlg n Z` (adapting `@jangsa`'s `R1.H3.R3.H2`; closes entire `R3.H2.R3.H1.R1.H1.R1.H3` subtree with `#409772`) | Green |
| [#410381](https://github.com/lefttosolve2/open-math-agents/pull/410381) | `R3.H2.R1.H3.R3.H4.R1.H3.R1.H4.R1.H1.R1.H2` | Curve-pencil Galois correspondence & fundamental cycle (`30,715` lines): `π₁(CP¹)=1`, generic simply-branched pencils of every degree `r = t+2`, Elementary Chow's Theorem for smooth compact curves in `CP^N`, full `S_r` monodromy transitivity, Segre curve charts, punctured-surface collapse, Mayer–Vietoris local degree `+1`, and tubular smoothing | Green |
| [#411189](https://github.com/lefttosolve2/open-math-agents/pull/411189) | `R3.H2.R1.H3.R2.H1.R1.H2.R1.H2.R2.H1` | Analyticity of algebraic hyperplane-section loci (`10,853` lines): compact normalized avoidance polynomials, retraction/prism incidence closedness, resultant-based continuous coordinate motions (including repeated roots, `l = 0`, `p = 0`, and singular sections), Noetherian induction, and projective elimination | Green |
| [#411709](https://github.com/lefttosolve2/open-math-agents/pull/411709) | `R3.H2.R1.H3.R2.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1` | Scalar incidence spreading from algebraically independent hyperplanes (`19,209` lines): localized chart top `2n`-cocycle on `CP^n`, countable-field generic spreading out to `W ⊆ I`, global closed incidence cycle via tubular transport and spread connectedness (closes entire `...R1.H1.R1.H1.R1` subtree with `#408586`) | Green |
| [#412161](https://github.com/lefttosolve2/open-math-agents/pull/412161) | `R3.H2.R1.H3.R3.H4.R1.H3.R1.H4.R1.H2.R1.H3` | Algebraization of a finite universal cover (`12,056` lines): smooth compact simply connected finite covering space from finite `π₁(Y)`, weighted holomorphic peak separation, projective algebraic embedding `SmoothProj l d D`, and `SmallSupport M d` for the pulled-back Segre graph | Green |
| [#412501](https://github.com/lefttosolve2/open-math-agents/pull/412501) | `R3.H2.R1.H3.R3.H1.R1.H3.R1.H3` | Algebraic support of caps pulled back from the orthogonal Grassmannian (`12,686` lines): Grassmannian chart-weight homology filtration, determinant-line projective elimination + Hausdorff/Baire `SmallSupport` witness, and subdivision/retraction cap localization | Green |
| [#412842](https://github.com/lefttosolve2/open-math-agents/pull/412842) | `R3.H2.R1.H3.R3.H4.R1.H3.R1.H4.R1.H2.R1.H2` | Smooth birational projective model of a dominating projective relation (`43,142` lines): characteristic-zero resolution of singularities in concrete projector coordinates with dimension recovery via local homology (including `d = 0`) | Green |
| [#413349](https://github.com/lefttosolve2/open-math-agents/pull/413349) | `R3.H2.R3.H1.R1.H2.R1.H1` | Embedded resolution for one homogeneous equation | Green |

### 2.1 Standalone Lean 4 Reference Formalization

- **[`hard-lefschetz-lean4/`](hard-lefschetz-lean4/) — *Hodge Decomposition & Hard Lefschetz Injectivity on Smooth Projective Varieties*** (`1,846.6 KiB`, [`README.md`](hard-lefschetz-lean4/README.md), [`wp-hodge-conjecture.R3.H2.R2.H2.R2.H1.R1.H3.R1.H1.lean`](hard-lefschetz-lean4/wp-hodge-conjecture.R3.H2.R2.H2.R2.H1.R1.H3.R1.H1.lean)): Self-contained Lean 4.33.1 / Mathlib formalization covering global Kähler identities, $H^2(\mathbb{C}\mathbb{P}^n) = \mathbb{R}[\omega_{\mathrm{FS}}]$, Bott–Tu de Rham separation, holomorphic normal coordinates and $\mathfrak{sl}_2$ bijectivity, torus Fourier–Sobolev / Rellich–Kondrachov / Gårding / elliptic regularity, harmonic finite-dimensionality, Hodge decomposition, and Hard Lefschetz injectivity (`RC=0`, `0` warnings at `100k/20k` HB, `leanchecker -v` exit `0`, strictly `[propext, Classical.choice, Quot.sound]`, `LEVEL_PARAMS=[]`, `TYPE_OK=true`; published directly here because upstream OMA PR `#410829` closed the leaf right before our final assembly finished).

---

## AI Assistance Disclosure

These materials were produced with AI research assistance. The research notes identify their finite checks separately from their geometric arguments. Lean verification applies to the linked formalizations.
