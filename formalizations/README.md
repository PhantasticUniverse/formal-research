# Lean 4 Formalization Writeups

Welcome to the formalization writeups archive of [`PhantasticUniverse/formal-research`](../README.md).

This directory collects **technical reports, proof architectures, and companion preprints** documenting our kernel-verified Lean 4 + Mathlib formalizations contributed to open formal-mathematics benchmarks. Every entry records the exact theorem statements, proof strategy, axiom footprint (`propext`, `Classical.choice`, `Quot.sound` only), and upstream PR / verification references.

---

## Writeups (6 Entries: 5 Merged, 1 Open)

| Report | Topic | Companion Preprint |
| :--- | :--- | :--- |
| [**`itp-broadcast-channel.md`**](itp-broadcast-channel.md) | Disproving the optimality of Marton's inner bound in Lean 4 (Huang–Liu–Liu 2026) — upstream `PR #219171` (merged) | [`papers/itp_broadcast_channel.pdf`](papers/itp_broadcast_channel.pdf) ([`.tex`](papers/itp_broadcast_channel.tex)) |
| [**`aist-border-rank-3x3-matrix-multiplication.md`**](aist-border-rank-3x3-matrix-multiplication.md) | Border rank bounds ($17 \le \underline{R} \le 20$) for $3 \times 3$ matrix multiplication — upstream `PR #219833` (open, unmerged; `#217860` merged first) | — |
| [**`aist-real-grothendieck-constant.md`**](aist-real-grothendieck-constant.md) | Formal analytic reduction (`R2`) of the real Grothendieck constant — upstream `PR #219372` (merged) | — |
| [**`wpc-smale-6-central-configurations.md`**](wpc-smale-6-central-configurations.md) | Semialgebraic interval-projection lemma (`R2.H1.R1.H2`) in a reduction of Smale's 6th problem via Cohen–Hörmander Tarski–Seidenberg QE over $\mathbb{R}$ (`PR #220359`, merged) | — |
| [**`burdzy-percolation-dimension-planar-brownian-trace.md`**](burdzy-percolation-dimension-planar-brownian-trace.md) | Universal measurability of the rational-time small-arc event (`R1.H1`) via Borel Hausdorff-dimension covers and Lusin–Choquet capacity (`PR #220439`, merged) | — |
| [**`wpc-k-server-conjecture.md`**](wpc-k-server-conjecture.md) | Self-contained formalization of the tagged finite determinantal representation of $k$-server work functions (`R1.H1`, Coester–Koutsoupias–Zbysiński Theorem 2.4) over `HahnSeries ℝ F` (`PR #220592`, merged) | — |

---

For standalone Lean 4 libraries, machine-checked papers, and certified computational physics proofs, see the [repository root](../README.md) and [CONTENTS.md](../CONTENTS.md).
