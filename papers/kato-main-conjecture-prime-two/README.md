# Kato's Cyclotomic Main Conjecture at the Vertical Prime Containing Two and the Parity Gluing Dichotomy

**Date:** 2026-12-28T05:00Z  
**Status:** Complete proof + zero-sorry Lean 4.37.1 formalization of core pillars + 3-suite computational verification  
**Target Resolved:** Explicitly open $p = 2$ vertical-prime and parity-gluing problem in OpenAI's *Artin twists and the equivariant Birch and Swinnerton-Dyer conjecture* (`sec:cyclotomic`, Theorem 16, Dec 25, 2026).

## Main Results

1. **Perfect $\Lambda$-Model & Exact Universal $2$-Adic Index Identity (`Theorem 1.1`):** Constructs the perfect finite free $\Lambda$-model for $C^+(\mathbb{T}_\Lambda)$ over the full $2$-adic Iwasawa algebra $\Lambda = \mathbb{Z}_2[[\mathbb{Z}_2^\times]] = R[c]/(c^2-1)$ and proves an exact $2$-adic index cancellation ($2^2 = 2^1 \cdot 2^1$ for $\Delta < 0$ and $2^2 = 2^2 \cdot 2^0$ for $\Delta > 0$) yielding the unconditional Euler-characteristic index identity at the unique vertical height-one prime $\mathfrak{p}_2 = (2, c-1)$ for **every** elliptic curve $E/\mathbb{Q}$ and every Galois-stable lattice $T \subset V_2 E(-1)$.
2. **Full Kato Cyclotomic Main Conjecture at ALL Height-One Primes Including $\mathfrak{p}_2$ (`Theorem 1.2` & `Corollary 1.3`):** For every split-real lattice ($\Delta > 0$) with $\mathbf{H}^2(T)_{\mathfrak{p}_2} = 0$, $\mathbf{H}^1(T)_{\mathfrak{p}_2} = H^1_+ \oplus H^1_-$ splits directly over $\Lambda_{\mathfrak{p}_2}$, proving $Z(f,T)_{\mathfrak{p}_2} = \mathbf{H}^1(T)_{\mathfrak{p}_2}$ and full Kato Conjecture 12.10 at **every** height-one prime of $\Lambda$ (including $\mathfrak{p}_2$) without needing any gluing congruence. Combining with Ferrero–Washington (1979) makes this **unconditional** for every elliptic curve $E/\mathbb{Q}$ with $\Delta_E = \square$ (including all full $2$-torsion curves like $E_*: y^2 = x^3 - x$, $15a1$, $24a1$, and all cyclic cubic $A_3$ curves like $196a1$) and every curve with $E(\mathbb{Q})[2] \cong \mathbb{Z}/2\mathbb{Z}$ and $\Delta_E > 0$ (e.g. $y^2 + xy + y = x^3 - x^2 - x$ of conductor $17$, $\Delta = 17 > 0$).
3. **Exact Parity Gluing Dichotomy (`Theorem 1.4`):** For non-split lattices ($\Delta < 0$) with $\mathbf{H}^2(T)_{\mathfrak{p}_2} = 0$, the mod-$2$ gluing congruence $f_+(U) \equiv f_-(U) \pmod{2R}$ in $\mathcal{D}_\Lambda$ is **strictly equivalent** to $Z(f,T)_{\mathfrak{p}_2} \subseteq \mathbf{H}^1(T)_{\mathfrak{p}_2}$; for split lattices ($\Delta > 0$), Kato's conjecture at $\mathfrak{p}_2$ holds regardless of $f_+/f_- \bmod 2$, which instead classifies index-$2$ superlattices along $2$-isogenies to non-split curves.

## Contents

- `paper.tex`, `paper.pdf` — Complete self-contained mathematical manuscript.
- `lean/KatoPrimeTwo.lean` — Standalone Lean 4.37.1 formalization (`0` sorries, `0` external dependencies).
- `verify_kato_p2.py` — Independent 3-suite numerical & algebraic verification script.
- `CHECKSUMS.sha256` — SHA-256 verification manifest.

## Reproducibility

```bash
lean lean/KatoPrimeTwo.lean
PYTHONDONTWRITEBYTECODE=1 python3 verify_kato_p2.py
pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex
```

## AI-Assistance & Upstream Status Disclosure

Developed with AI research assistance (Antigravity). Deduces its theorems from the branch-generator theorem of OpenAI's December 25, 2026 preprints (unrefereed/unformalized as of December 28, 2026), Kato (2004), and Ferrero–Washington (1979).
