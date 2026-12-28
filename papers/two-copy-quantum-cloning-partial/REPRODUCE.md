# Deterministic Reproduction Guide (`PC-90170` Partial Results)

- **Problem:** Unrestricted Two-Player, Two-Copy Quantum Cloning Game $\mathrm{QCG}_2^{\times 2}$ (`PC-90170` / `arXiv:2608.00930v1`)
- **Timestamp (UTC):** `2026-12-27T23:47Z`
- **Dependencies:** **Python 3.9+ standard library only** (`__future__`, `fractions`). Zero third-party packages (`pip` not required), zero semidefinite programming solvers, zero SciPy/NumPy, zero floating-point arithmetic, and zero network or filesystem write access.
- **Memory Envelope:** `<= 1,003.56 MiB` measured child Peak RSS (`< 2,048 MiB` hard ceiling).

---

## 1. Quick Start (Full Integrity + Zero-Float Suite)

Run all commands from inside `results/two-copy-quantum-cloning-partial/`:

```bash
# 1. Verify cryptographic SHA-256 digests of all 17 non-manifest files
shasum -a 256 -c SHA256SUMS.txt

# 2. Verify AST zero-float & pure-stdlib compliance across all 13 verifiers
PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error -c '
import ast, glob
FORBIDDEN = {"float", "complex", "open", "eval", "exec", "__import__"}
for p in sorted(glob.glob("check/verify_*.py")):
    with open(p, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=p)
    imps = set()
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            imps.update(a.name for a in n.names)
        elif isinstance(n, ast.ImportFrom):
            imps.add(n.module or "")
        elif isinstance(n, ast.Constant):
            assert not isinstance(n.value, (float, complex)), (p, n.lineno)
        elif isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
            assert n.func.id not in FORBIDDEN, (p, n.lineno, n.func.id)
    assert sorted(imps) == ["__future__", "fractions"], (p, imps)
print("AST_ZERO_FLOAT_OK: 13/13 scripts use strictly [__future__, fractions] with 0 floats/complex.")
'

# 3. Execute all 13 standalone zero-float verifiers deterministically
for f in check/verify_*.py; do
  echo ">>> Running $f"
  PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error "$f" || exit 1
done
```

For faster multi-core replay (`~2.3 min` wall-clock on Python 3.12 using 4 workers, keeping aggregate RAM `< 1.5 GiB`):

```bash
printf '%s\0' check/verify_*.py | xargs -0 -n 1 -P 4 sh -c 'PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error "$1"' _
```

---

## 2. Per-Script Reproduction Timings and Exact Digests

Measured on macOS (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error`) across both Python 3.12 and stock `/usr/bin/python3` (Python 3.9). Every script exited with code `0`, `0 B` `stderr`, and **byte-for-byte identical `stdout`** across Python 3.12 and Python 3.9:

| Script in `check/` | Theorems Certified (`PROOF.md`) | Size (B) | `stdout` (B) | Py 3.12 (s) | Py 3.9 (s) | SHA-256 Digest |
| :--- | :--- | ---: | ---: | ---: | ---: | :--- |
| [`verify_01_global_23sq_571_over_992.py`](check/verify_01_global_23sq_571_over_992.py) | Thm 1.1, Thm 1.2 (`571/992`), Thm 5.1(1) | `108,444` | `3,751` | `136.17` | `207.28` | `254e24667418ac71e1693e71050ee9bc7507136c3e75e6e53123da7472f441d7` |
| [`verify_02_bell_schur_and_const_det.py`](check/verify_02_bell_schur_and_const_det.py) | Thm 2.1(1–3), Thm 4.1(1) (`0.857/0.697`), Thm 4.2(1) | `83,753` | `2,035` | `5.80` | `9.26` | `c3b74ff25db8e9dd85df268d1361cf7f4eaf7ae2988da900ee4717e9897048da` |
| [`verify_03_nonlocal_gauge_and_moduli.py`](check/verify_03_nonlocal_gauge_and_moduli.py) | Thm 2.2 ($(9 d_E^2+5)$-D gauge, const-`3`), Thm 3.1–3.2 | `135,208` | `2,318` | `1.80` | `3.51` | `cac2aebe7456794cbb1eb6a6440afa133e78d72898a1f34075d7ea49f16acd37` |
| [`verify_04_patel_128d_open_ball_and_2d_closures.py`](check/verify_04_patel_128d_open_ball_and_2d_closures.py) | Thm 3.1, Thm 3.2 (`128D` ball `1/1,500,000`), Thm 4.1(2–3) | `131,083` | `2,522` | `26.71` | `60.51` | `c0404c87e946565052c8e0c101b0f9d0582990947fbbf14ee30d90ab20422912` |
| [`verify_05_double_cartan_weyl_18d.py`](check/verify_05_double_cartan_weyl_18d.py) | Thm 4.2(1) (`18D` Double Cartan–Weyl), Thm 5.1(2) | `82,874` | `2,251` | `21.97` | `47.43` | `d124eaf4205d776d9893c88673df470dd1322df07126c6b6f07636c86f903341` |
| [`verify_06_extremal_boundary_18d.py`](check/verify_06_extremal_boundary_18d.py) | Thm 4.2(2) (`18D` $\|D\|=1$ & tubes), Thm 5.1(3) | `90,204` | `2,300` | `51.51` | `89.73` | `02f726612409ec4ff890234203ad996a5f1c084511070d5ef6153070980104f2` |
| [`verify_07_one_product_gate_23d.py`](check/verify_07_one_product_gate_23d.py) | Thm 2.1(4), Thm 4.3 (`23D` $U(4)\times(U(2)\otimes U(2))$ & tubes) | `70,973` | `831` | `13.76` | `18.16` | `31d79284fa96e2d7a21172c63037d584f5cb2262eee11580b053a965e1b19ac8` |
| [`verify_08_block_monomial_and_double_peel_nogo.py`](check/verify_08_block_monomial_and_double_peel_nogo.py) | Thm 4.4(1) (Block-Monomial DU), Thm 5.1(4) (Double-Peel No-Go) | `73,102` | `3,208` | `2.53` | `4.54` | `ad99741c5b153bc82a6d115f6f10da4527dd28c627eb05088fcca73c9288ae7b` |
| [`verify_09_du2m_deformation_manifold.py`](check/verify_09_du2m_deformation_manifold.py) | Thm 3.1 (`128D` Morse–Bott), Thm 4.4(2) ($\mathrm{DU}(2m)$), Thm 5.1(2) | `83,368` | `998` | `3.66` | `7.19` | `086557cf580c175de96cbc22e01943bd6911f341e402f0189ef63d65776acf64` |
| [`verify_10_du_ellipse_and_high_d_corner.py`](check/verify_10_du_ellipse_and_high_d_corner.py) | Thm 4.1(4) (High-$D$ Corner `1/8`), Thm 4.4(3) (`3/2` DU Ellipse) | `79,581` | `1,566` | `0.27` | `0.63` | `4f2c222d0ac2b47e2489eed80b52c22ac102cddaa67b236b28c7055fe329f578` |
| [`verify_11_entangling_sum_uncertainty_1590.py`](check/verify_11_entangling_sum_uncertainty_1590.py) | Thm 4.1(2–3) (`1.590` sum-uncertainty & Dual C-U `1.347`) | `48,948` | `2,820` | `0.11` | `0.22` | `06e695fa9a8f02de0c14e01134369e6fc4b63415bbde1eed59809e9f29e87132` |
| [`verify_12_clifford_du_wall_buster.py`](check/verify_12_clifford_du_wall_buster.py) | Thm 2.2(2), Thm 5.2 (Clifford DU Wall-Buster `2.3268`) | `89,643` | `3,176` | `8.92` | `31.07` | `54c78b67f3d5baa0248a34f936037c544f178b803c6d8ef371aac41813617134` |
| [`verify_13_unitarity_coupled_global_bell_schur.py`](check/verify_13_unitarity_coupled_global_bell_schur.py) | Thm 5.3 ($\lambda_{\mathrm{glob}} = 2.33659 < \lambda_{\mathrm{unc}}$), Thm 4.1(3) | `52,891` | `2,568` | `9.06` | `23.51` | `617329e7c536fe7a75ce4a7b0e411e07f6d466c7e4896e6cd6af84adf6b6f6b1` |
| **Total (Sequential)** | **All 13 Standalone Zero-Float Certificates** | **`1,130,072`** | **`30,344`** | **`282.24`** | **`503.06`** | **`13/13 PASS` (`0 B` `stderr`, Peak RSS `1,003.56 MiB`)** |
