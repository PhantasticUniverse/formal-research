# Contents

Complete index of the 23 externally reviewed and audited research items in `PhantasticUniverse/formal-research`.

## 1. Machine-Checked Papers (`papers/`)

| Directory | Title | Proof System | Toolchain |
| :--- | :--- | :--- | :--- |
| [`papers/broadcast-cardinality/`](papers/broadcast-cardinality/) | *The Geometry of Auxiliary-Variable Complexity in Broadcast Information Theory* (v2.0; simultaneous common-observable subspace bounds, sharp channel-rank & noisy BSC sharpness, factor-2 surrogate sharpness, operational Marton sum-rate TV continuity & non-additivity) | Lean 4 + Mathlib (`12,754` lines, 35 theorems, zero `sorry`, standard axioms only, `leanchecker` clean) | `leanprover/lean4:v4.33.1` |

## 2. Reusable Lean 4 Libraries (`libraries/`)

| Directory | Topic | Proof System | Toolchain |
| :--- | :--- | :--- | :--- |
| [`libraries/congruent-number/`](libraries/congruent-number/) | Standalone congruent-number arithmetic-geometry library: general $j=1728$ DVR local-polynomial invariance, square-stripping $L$-function & Mordell–Weil invariance, Fermat–Genocchi infinite descent, and combined square-class rank-zero corollary | Lean 4 + Mathlib (`1,866` lines, 6 modules, 8 principal public theorems, zero `sorry`, standard axioms only, `leanchecker` clean) | `leanprover/lean4:v4.33.1` |
| [`libraries/tarski-seidenberg/`](libraries/tarski-seidenberg/) | Standalone semantic Tarski–Seidenberg real quantifier elimination & semialgebraic sets over $\mathbb{R}$ via the Cohen–Hörmander sign-table construction (Boolean closure, iterated projection, 1D interval dichotomy) | Lean 4 + Mathlib (`2,795` lines, 15 principal audited theorems, zero `sorry`, standard axioms only, `leanchecker` clean) | `leanprover/lean4:v4.33.1` |

## 3. Certified Computational Physics (`physics/`)

Each directory contains `README.md`, standalone hardened verifier `run.py`, and certified interval `claim.json`.

| Slug | Certified Interval | Summary |
| :--- | :--- | :--- |
| [`pythagorean-three-body-problem-escape-proof`](physics/pythagorean-three-body-problem-escape-proof/) | `["1", "1"]` | **Complete computer-assisted proof** of permanent escape ($m_1=3$), permanent binary confinement ($|r(t)| \le 1.4951 < 1.6$), and global non-collision ($t \ge 0$) for Burrau's 1913 Pythagorean three-body problem (15,700 validated order-28 Taylor + Lohner QR steps to $T \approx 61.46$, exact `Fraction` $E=-769/60$ and $L_{\mathrm{tot}}=0$ containment, and 256-bit analytic tidal-torque bootstrap on $[T, \infty)$) |
| [`cubic-lattice-saw-connective-constant`](physics/cubic-lattice-saw-connective-constant/) | `[46307/10000, 59233/12500]` | Certified enclosure for the 3D simple-cubic self-avoiding walk connective constant (hardened `run.py`, zero `mp.mpf` float-rounded bounds) |
| [`growth-constant-polyhexes-triangular-lattice-site-animals`](physics/growth-constant-polyhexes-triangular-lattice-site-animals/) | `[2513/500, 27933/5000]` | Certified two-sided enclosure $5.026 \le \lambda_H \le 5.5866$ for the growth constant of fixed polyhexes / triangular-lattice site animals (100% exact integer arithmetic: $W=18$ twisted cylinder + 28,595-state pair-collision-branched recurrence, $-49.03\%$ width vs. Vöge & Guttmann 2003) |
| [`standard-map-no-invariant-circles-above-greene-threshold`](physics/standard-map-no-invariant-circles-above-greene-threshold/) | `[0.9716, 0.974]` | Certified converse-KAM upper bound $K^* \le 0.974$ for the Chirikov–Taylor standard map (hardened `run.py`, zero libm trig or `mpf` shortcuts) |
| [`bb84-one-way-error-threshold`](physics/bb84-one-way-error-threshold/) | `[1311510107076601/10^16, 1464466094067263/10^16]` | Independent two-sided certification of the BB84 one-way QKD error threshold (80-digit `mpmath.iv` Chernoff lower bound + exact $\mathbb{Q}(\sqrt{2}, i)$ algebraic upper bound) |
| [`couette-2d-global-stability-reynolds`](physics/couette-2d-global-stability-reynolds/) | `[0, 1/210]` | Certified global asymptotic stability of 2D plane Couette flow for every $Re \in (0, 210]$ at $L = 1659/1000$ (8 exact `mpmath.iv` Gram–Schmidt modes, resolved–tail coupling, pure `mpmath.iv` Cholesky residual PD certification) |
| [`classical-henon-map-attracting-periodic-orbit`](physics/classical-henon-map-attracting-periodic-orbit/) | `[0, 1/38]` | Exhaustive exclusion of attracting periodic orbits up to period $37$ in Hénon's trapping quadrilateral ($a=1.4, b=0.3$) via $L=20$ SFT minimal-rotation enumeration and $O(p^2)$ Centered-Quadratic Krawczyk contraction |
| [`growth-constant-polyiamonds-honeycomb-site-animals`](physics/growth-constant-polyiamonds-honeycomb-site-animals/) | `[7427/2500, 16117/5000]` | Certified two-sided enclosure $2.9708 \le \lambda_T \le 3.2234$ for the growth constant of polyiamonds / honeycomb site animals (100% exact integer arithmetic: $W=25$ compressed twisted cylinder + 988-pattern Bellman convolutional recurrence) |
| [`hausdorff-dimension-classical-lorenz-attractor`](physics/hausdorff-dimension-classical-lorenz-attractor/) | `[2053/1000, 2401313/1000000]` | Certified Hausdorff dimension enclosure $2.053 \le \dim_H(\Lambda) \le 2.401313$ for the classical Lorenz attractor (validated QR-Lohner first-return enclosures, 15-state SCC Perron–Frobenius + weak-limit Frostman bound, explicit inclusion in Immler's 800-rectangle AFP trapping region $N$) |
| [`henon-map-topological-entropy`](physics/henon-map-topological-entropy/) | `[46469/100000, 1309/2000]` | Certified upper bound $h_{\mathrm{top}}(H) \le 0.6545$ for the classical Hénon map ($a=1.4, b=0.3$) via exact dyadic spatial transitions, 30-digit directed `mpmath.iv` projective-cone lift, and exact `int64` cohomological potential (closing $99.41\%$ of the gap to $\log|\lambda_1(p_+)|$) |
| [`honeycomb-lattice-monomer-dimer-entropy`](physics/honeycomb-lattice-monomer-dimer-entropy/) | `["0.5817003663789093", "0.5817003663803039"]` | Certified two-sided enclosure for the monomer-dimer entropy of the honeycomb lattice (width $1.3946 \times 10^{-12}$, **$2{,}237\times$ tighter** than Abért–Csikvári–Hubai 2015) via exact arbitrary-precision integer Godsil SAW-tree moments $M_0, \dots, M_{34}$ ($D_3$ symmetry) and 120-digit `mpmath.iv` Hermite–Radau bounds on $[0, 8]$ (`PR #221510`, independently reproduced via C++ enumerator + pure-rational verifier) |
| [`oriented-bond-percolation-threshold-square-lattice`](physics/oriented-bond-percolation-threshold-square-lattice/) | `[6389/10000, 2/3]` | Certified lower bound $p_c \ge 0.6389$ for 2D oriented bond percolation on the square lattice ($k=21$ dominating right-edge chain, $2^{21}$ states, 100% exact upward-rounded `int64` butterfly with common denominator $D=10^8$, zero floating-point trust; cutting $25.7\%$ of the remaining lower gap vs. Couronné 2023/2025) |
| [`ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet`](physics/ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet/) | `["-0.593674", "-0.490285"]` | Certified lower bound $e_0 \ge -0.593674$ (breaking the $-0.60$ milestone on a 12-site cluster, closing $52.2\%$ of the gap vs. $-0.641350$) via symmetry-canceling dual operators / noncommutative-SOS exact integer Ozaki Cholesky + 100% exact integer/rational MPS upper bound (`0.79 s`, zero `mpmath`) |
| [`ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet`](physics/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet/) | `["-9/16", "-0.478618"]` | Certified upper bound $e_0 \le -0.478618$ via a 768-site periodic MPS with exact Python `int` tiling determinant and 50-digit `mpmath.iv` Higham-bounded repeated squaring (`2.61 s`), paired with an independent exact rational reproduction of Kránitz & Penc's (2026) 7-site bowtie lower bound $-9/16$ |

## 4. Lean 4 Formalization Writeups (`formalizations/`)

| File | Topic |
| :--- | :--- |
| [`itp-broadcast-channel.md`](formalizations/itp-broadcast-channel.md) | Disproving the optimality of Marton's inner bound in Lean 4 |
| [`aist-border-rank-3x3-matrix-multiplication.md`](formalizations/aist-border-rank-3x3-matrix-multiplication.md) | Machine-checked proof of border rank bounds for $3 \times 3$ matrix multiplication |
| [`aist-real-grothendieck-constant.md`](formalizations/aist-real-grothendieck-constant.md) | Formal analytic reduction of the real Grothendieck constant |
| [`wpc-smale-6-central-configurations.md`](formalizations/wpc-smale-6-central-configurations.md) | Semialgebraic interval-projection lemma (`R2.H1.R1.H2`) in a reduction of Smale's 6th problem (not a finiteness proof; proved via Cohen–Hörmander Tarski–Seidenberg QE over $\mathbb{R}$, `PR #220359`, CI `SUCCESS`) |
| [`burdzy-percolation-dimension-planar-brownian-trace.md`](formalizations/burdzy-percolation-dimension-planar-brownian-trace.md) | Universal measurability of the rational-time small-arc event (`R1.H1`) via Borel Hausdorff-dimension covers and self-contained Choquet–Lusin theorem `ArcBorel.analyticSet_nullMeasurableSet` (`PR #220439`, CI `ACCEPTED`) |
| [`wpc-k-server-conjecture.md`](formalizations/wpc-k-server-conjecture.md) | Independent self-contained formalization of the finite determinantal representation of $k$-server work functions (`R1.H1`, Theorem 2.4 of Coester–Koutsoupias–Zbysiński) via successive indeterminate extensions over `HahnSeries ℝ F` (`PR #220592`, CI `ACCEPTED`) |
