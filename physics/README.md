# Certified Computational Physics

Welcome to the computational physics archive of [`PhantasticUniverse/formal-research`](../README.md).

Every directory below contains a **self-contained, deterministic, computer-assisted proof** establishing a rigorous mathematical bound for a classic open problem in statistical mechanics, dynamical systems, fluid mechanics, or quantum information. Nothing here is a heuristic estimate or Monte Carlo fit: every result is certified using **exact integer/rational arithmetic** or **outward-rounded interval arithmetic** (`mpmath.iv`), and every verifier is executed from scratch by [GitHub Actions CI](../.github/workflows/verify.yml) on every commit.

---

## Certified Results (16 Audited Entries: 15 Python/Interval + 1 Pure Lean 4)

| Problem | Certified Bound / Theorem | Prior Published Benchmark | Certification Method |
| :--- | :--- | :--- | :--- |
| [**Deep-Water Extreme Stokes Wave — Limiting Steepness**](deep-water-stokes-wave-limiting-steepness/) | $0.14106348055 \le H/\lambda \le 0.14106348742$ (**width $6.870 \times 10^{-9} < 10^{-8}$, full-target solve**) | Numerical benchmark $0.14106348398\ldots$ (Williams 1981; Maklakov 2002; Lukomsky et al. 2002); Amick–Fraenkel–Toland (1982); Kobayashi (2010) uniqueness | Exact preimage eigenbasis for Nekrasov's singular integral equation, certified $L^\infty$ Banach contraction ($L_{\mathrm{ball}} \le 0.94850 < 1$, $r = 5.6242 \times 10^{-9}$), outward-rounded `mpmath.iv` steepness enclosure |
| [**Monostable Homogeneous 9-Simplex (Lean 4)**](monostable-homogeneous-simplex-dimension-nine/) | No monostable homogeneous $9$-simplex exists (`main`); every nondegenerate $9$-simplex has $\ge 2$ stable facets (`exists_two_stable_facets`) | Dawson (1985), Dawson–Finbow (2001, $d \le 8$); Papp–Regős–Domokos–Bozóki (2023, `arXiv:2302.04252`, Corollary 6) | End-to-end Lean 4.33.1 proof (`lean/`): dual barycentric gradients, rooted-tree reduction to all $719 = \mathrm{A000081}(10)$ unlabeled trees, exact-integer fraction-free Bareiss SPD certificates (`decide`), `leanchecker` clean |
| [**Meissel–Burrau Pythagorean Three-Body Problem**](pythagorean-three-body-problem-escape-proof/) | $\chi = 1$ (`["1", "1"]` pass/fail flag; $|R(t)| \to \infty$, $0.001974 < |r(t)| \le 1.4951$) | Szebehely & Peters (1967, numerical); Jeomseon (2026, Zenodo `10.5281/zenodo.23317643`, CAP with Yoshida criterion) | Independent confirmation: 8D Jacobi reduction, 15,700 validated order-28 Taylor + Lohner QR steps to $T \approx 61.46$ (reference-run box radius $\le 5.47 \times 10^{-12}$) + self-contained 256-bit analytic tidal-torque bootstrap & post-$T$ binary separation floor on $[T, \infty)$ |
| [**2D Plane Couette Flow — Global Stability**](couette-2d-global-stability-reynolds/) | $Re_G \ge 210$ | $Re_G \ge 177.2$ (Joseph 1966) | 8-mode exact `mpmath.iv` Gram–Schmidt basis, resolved–tail coupling, pure `mpmath.iv` Cholesky PD certificate |
| [**2D Oriented Bond Percolation (Square Lattice)**](oriented-bond-percolation-threshold-square-lattice/) | $0.6389 \le p_c \le \frac{2}{3}$ | $0.636893 \le p_c \le \frac{2}{3}$ (Couronné 2023/2025; Liggett 1995) | $k = 21$ ($2^{21}$ states) dominating right-edge Lyapunov drift, 100% exact upward-rounded `int64` butterfly ($D = 10^8$) |
| [**3D Cubic-Lattice Self-Avoiding Walks**](cubic-lattice-saw-connective-constant/) | $4.6307 \le \mu_3 \le 4.73864$ | $4.572 \le \mu_3 \le 4.756$ (Pönitz & Tittmann 2000) | Exact integer transfer-matrix / bridge-counting & finite-memory loop-avoiding enclosures |
| [**BB84 One-Way QKD Error Threshold**](bb84-one-way-error-threshold/) | $0.13303 \le Q_{\mathrm{1\text{-}way}} \le 0.146446\ldots$ | Kern–Renes (2008) $0.129379$; prior certified $0.131151$ / $0.132$; Moroder–Curty–Lütkenhaus (2006) UB | $k = 260$ ferromagnetic correlated preprocessing, exact Schur–Weyl Krawtchouk + 145-digit `mpmath.iv` Löwner–Heinz Cholesky LB (independently verified 75/75 sectors) + exact $\mathbb{Q}(\sqrt{2}, i)$ algebraic UB |
| [**Chirikov–Taylor Standard Map**](standard-map-no-invariant-circles-above-greene-threshold/) | $0.9716 \le K^* \le 0.974$ | $K^* \le 0.975$ (Jungreis 1991) | Certified converse-KAM cone-field / non-existence of rotational invariant circles (zero libm trig) |
| [**Classical Hénon Map — Attracting Periodic Orbits**](classical-henon-map-attracting-periodic-orbit/) | $p^* \ge 38$ (none of period $\le 37$) | $p^* \ge 20$ (Galias 1998) | $L = 20$ SFT minimal-rotation enumeration + $O(p^2)$ Centered-Quadratic Krawczyk contraction |
| [**Classical Hénon Map — Topological Entropy**](henon-map-topological-entropy/) | $0.46469 \le h_{\mathrm{top}} \le 0.6545$ | $h_{\mathrm{top}} \le 0.6754$ (Newhouse–Berz 1993) | Exact dyadic spatial transitions, 30-digit `mpmath.iv` projective-cone lift, exact `int64` cohomological potential |
| [**Honeycomb Lattice Monomer-Dimer Entropy**](honeycomb-lattice-monomer-dimer-entropy/) | $0.5817003663789093 \le h_{\mathrm{hc}} \le 0.5817003663803039$ | $[0.58170036482, 0.58170036794]$ (Abért–Csikvári–Hubai 2015; **$2{,}237\times$ tighter**) | Exact integer Godsil SAW-tree moments $M_0, \dots, M_{34}$ ($D_3$ symmetry) + 120-digit `mpmath.iv` Hermite–Radau bounds on $[0, 8]$ |
| [**Classical Lorenz Attractor — Hausdorff Dimension**](hausdorff-dimension-classical-lorenz-attractor/) | $2.053 \le \dim_H(\Lambda) \le 2.401313$ | $\dim_H(\Lambda) > 2$ (Tucker 2002, qualitative); UB $2.401313$ (Leonov 2001/2002) | Validated QR-Lohner first-return enclosures, 15-state SCC + weak-limit Frostman measure, Immler AFP trapping region |
| [**Polyhexes (Triangular-Lattice Site Animals)**](growth-constant-polyhexes-triangular-lattice-site-animals/) | $5.026 \le \lambda_H \le 5.5866$ | $4.8049 \le \lambda_H \le 5.9047$ (Vöge & Guttmann 2003) | 100% exact integer arithmetic: $W = 18$ twisted cylinder + 28,595-state pair-collision-branched recurrence |
| [**Polyiamonds (Honeycomb Site Animals)**](growth-constant-polyiamonds-honeycomb-site-animals/) | $2.9708 \le \lambda_T \le 3.2234$ | $2.8424 \le \lambda_T \le 3.6050$ (Barequet & Shalah 2019) | 100% exact integer arithmetic: $W = 25$ compressed twisted cylinder + 988-pattern Bellman convolutional recurrence |
| [**Pyrochlore Spin-1/2 Heisenberg Antiferromagnet**](ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet/) | $-0.539443 \le e_0 \le -0.478618$ | Published numerical UB $-0.489472$ (Schäfer et al., PRL 131, 096702, 2023); published 18-site LB $-0.549832$ (Kránitz & Penc, Z. Naturforsch. A 81, 2026); prior benchmark $-0.541548$ | 18-site crown $D_{3d}$ space-group-canceling dual-operator / noncommutative-SOS self-guarding exact `int64` Ozaki Cholesky LB (cracking $-0.540$, independently verified on all 12/12 blocks) + 768-site periodic MPS UB |
| [**Triangular Spin-1/2 Heisenberg Antiferromagnet**](ground-state-energy-spin-half-triangular-heisenberg-antiferromagnet/) | $-0.579761 \le e_0 \le -0.490285$ | LB $-0.641350$ (cluster baseline; prior 12-site $-0.593674$; cracks $-0.580$) | 16-site $D_3$ space-group-canceling dual-operator / noncommutative-SOS exact integer Ozaki Cholesky LB (independently verified with integer-only Gram checker) + exact integer MPS UB |

---

## How Each Directory Is Structured

Every numerical-certificate folder `physics/<slug>/` (15 entries) is completely self-contained and contains three core files (`README.md`, `run.py`, `claim.json`), while [`pythagorean-three-body-problem-escape-proof/`](pythagorean-three-body-problem-escape-proof/) also includes a companion Lean 4 project (`lean/`) and [`monostable-homogeneous-simplex-dimension-nine/`](monostable-homogeneous-simplex-dimension-nine/) is a pure Lean 4 machine-checked proof (`README.md` + `lean/`):

- **`README.md`** — Full mathematical proof sketch, theorem statements, certificate construction, runtime/memory profile, and primary-source literature references.
- **`run.py`** — Standalone, zero-network Python verifier that computes and certifies the bound from scratch (using only the Python 3 standard library, `numpy`, and where needed `mpmath`) and prints the certified interval as JSON to `stdout`.
- **`claim.json`** — The canonical rational/decimal interval that `run.py` must reproduce under **exact parsed JSON equality** in CI.

---

## Reproduce Locally

You only need Python 3.12+ with `numpy` and `mpmath` (`pip install numpy mpmath`).

To verify a single result:

```bash
cd physics/oriented-bond-percolation-threshold-square-lattice
python3 -I run.py
```

To verify **all 15 Python-certified results** against their `claim.json` files (matching GitHub Actions CI):

```bash
python3 - <<'EOF'
import glob, json, os, subprocess, sys

for cf in sorted(glob.glob("physics/*/claim.json")):
    d = os.path.dirname(cf)
    expected = json.load(open(cf, encoding="utf-8"))
    out = subprocess.check_output(["python3", "-I", "run.py"], cwd=d, text=True)
    actual = json.loads([ln for ln in out.splitlines() if ln.strip()][-1])
    assert actual == expected, f"Mismatch in {d}: {actual} != {expected}"
    print(f"PASS {os.path.basename(d)}: {actual}")
EOF
```

---

## Admission & Verification Standards

Entries are admitted to this archive only after:
1. **Zero unverified floating-point trust** — final inequalities are certified in exact integer/rational arithmetic or outward-rounded `mpmath.iv` interval arithmetic.
2. **Independent external audit & fault-injection testing** — mathematical arguments, boundary conditions, and verifier code are independently reviewed (including negative controls and perturbed-parameter failure tests).
3. **Continuous CI parity** — every push runs `python3 -I run.py` inside a clean Ubuntu runner and asserts exact equality with `claim.json`.

For the companion **Lean 4** machine-checked papers, reusable libraries, and formalization reports, see the [repository root](../README.md) and [CONTENTS.md](../CONTENTS.md).
