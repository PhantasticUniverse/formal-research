# Individual Leading Coefficients and Arithmetic Phases for Quartic and Sextic Dirichlet Twists

**Author:** Xavier Butler *(with AI research assistance)*  
**Date:** 2026-12-28T05:15Z  
**Status:** Complete proof + zero-sorry Lean 4.37.1 formalization of core pillars + 4-suite computational verification  
**Target Resolved:** Extends OpenAI's *Artin twists and the equivariant Birch and Swinnerton-Dyer conjecture* (Dec 25, 2026, Section 3.3, cubic twists only) to the complete imaginary-quadratic Dirichlet classification $m \in \{3, 4, 6\}$ (quartic and sextic twists, both even and odd parities, arbitrary analytic rank $d \ge 0$, and arbitrary conductors including $\gcd(a, N) > 1$).

## Main Results

1. **Universal Complex-Period Factorization (`Lemma 2.1`):** Proves $\Omega_{A,\mathbb{C}} = \Omega_A^+ |\Omega_A^-|$ identically for every abelian variety $A/\mathbb{R}$ of any dimension $g \ge 1$, canceling $c_\infty(A) = 2^t$ against $[H_1 : H_1^+\oplus H_1^-] = 2^{g-t}$.
2. **Quartic Twists of Elliptic Curves (`Theorem 1.2` & `Theorem 1.4(i)`):** Constructs the Gaussian Hermitian regulator $D_\chi$ on $M_2 = \ker(1+\gamma^2)$ over $\mathbb{Z}[i]$, proves exact parity-square cancellation $\chi(-N_E) 2^{r_K} \in (\mathbb{Q}(i)^\times)^2$ via $(-1)^{r_K} = \chi(N_E)^2$ and universal Kodaira stability $c_{p^4}(E) = c_{p^2}(E)$ across all fiber types, and removes $\gcd(a, N_E) = 1$ via Birch–Stevens modular symbols + Friedberg–Hoffstein transfer + quadratic reciprocity. Yields $X_\chi(E) \in \mathbb{Q}(i)^\times$ and $\arg X_\chi(E) \in \frac{\pi}{4}\mathbb{Z}$ for all elliptic curves $E/\mathbb{Q}$, all primitive quartic $\chi$ (even or odd), and all ranks $d \ge 0$.
3. **Sextic Twists of Modular Abelian Varieties (`Theorem 1.3` & `Theorem 1.4(ii)`):** Evaluates the $\Phi_6$-quotient via the Eisenstein lattice $M_\chi = \ker(1-\gamma+\gamma^2)$ over $\mathbb{Z}[\zeta_6]$ for arbitrary dimension $g \ge 1$, proving $X_\chi(A) \in \mathbb{Q}(\zeta_3)^\times$ and $\arg X_\chi(A) \in \frac{\pi}{6}\mathbb{Z}$ for all principally polarized $A/\mathbb{Q}$ ($\gcd(a, N_A) = 1$) and all modular $A \sim A_f$ of trivial nebentypus (arbitrary conductor, even or odd $\chi$, arbitrary rank $d \ge 0$).
4. **Complete Imaginary-Quadratic Phase Law (`Corollary 1.5`):** Completes the classification for all primitive Dirichlet characters with Dirichlet unit rank zero ($m \in \{3, 4, 6\}$).

## Contents

- `paper.tex`, `paper.pdf` — Complete self-contained mathematical manuscript.
- `lean/QuarticSexticBSD.lean` — Standalone Lean 4.37.1 formalization (`0` sorries, `0` external dependencies).
- `verify_quartic_sextic.py` — Independent 4-suite computational verification (random lattices, rank-0 & rank-1 $11a1$/$37a1$ evaluations, non-coprime $15a1\otimes\chi_5$ & $14a1\otimes\chi_7$, and exhaustive Kodaira fiber check).
- `CHECKSUMS.sha256` — SHA-256 verification manifest.

## Reproducibility

```bash
lean lean/QuarticSexticBSD.lean
PYTHONDONTWRITEBYTECODE=1 python3 verify_quartic_sextic.py
pdflatex -interaction=nonstopmode paper.tex && pdflatex -interaction=nonstopmode paper.tex
```

## AI-Assistance & Upstream Status Disclosure

Developed with AI research assistance (Antigravity). Deduces its theorems from the BSD leading-coefficient formula and Artin orbit-product theorems of OpenAI's December 25, 2026 preprints (unrefereed/unformalized as of December 28, 2026) together with standard published results.
