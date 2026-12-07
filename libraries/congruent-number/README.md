# Congruent-Number Elliptic Curves in Lean 4

A standalone, self-contained **Lean 4.33.1 / Mathlib** library for the congruent-number family of elliptic curves
$$E_n : y^2 = x^3 - n^2 x \quad (n \in \mathbb{N})$$
over $\mathbb{Q}$, combining:
1. **General $j = 1728$ local Euler polynomial invariance** over discrete valuation rings where $2$ is a unit or a uniformizer (`CongruentNumber.LocalPolynomial`);
2. **Square-stripping invariance** of both the formal Dirichlet series `WeierstrassCurve.LFunction` and the rational Mordell–Weil group $E_n(\mathbb{Q})$ (`CongruentNumber.SquareStripping`);
3. **Elementary Fermat–Genocchi infinite descent** (without Galois cohomology) proving $E_d(\mathbb{Q}) = E_d(\mathbb{Q})[2]$ for the four classical non-congruent families (`CongruentNumber.FermatGenocchi`);
4. **Combined square-multiple corollary** extending $2 \cdot P = 0$ to all square multiples $n = b^2 d$ ($b \ne 0$) of the four Fermat–Genocchi families (`CongruentNumber.Consequences`).

## Key Mathematical & Formalization Notes

- **Multiplication-by-two bridge (not a $2$-isogeny):** In `two_nsmul_eq_zero_of_no_congruent_squares`, any rational point $P = (x, y) \in E_d(\mathbb{Q})$ with $y \ne 0$ yields $r^2 - d = s^2$ and $r^2 + d = t^2$ in $\mathbb{Q}$ via the degree-$4$ **multiplication-by-two** $x$-coordinate formula
  $$x([2]P) = r^2, \qquad r = \frac{x^2 + d^2}{2y}, \qquad s = \frac{x^2 - 2dx - d^2}{2y}, \qquad t = \frac{x^2 + 2dx - d^2}{2y}.$$
  Clearing denominators produces a coprime natural-number solution to $u^2 + dw^2 = z^2$ and $z^2 + dw^2 = v^2$ with $w > 0$.
- **Elementary descent without Galois cohomology:** The proof of `no_congruent_squares` is purely elementary Fermat–Genocchi infinite descent in $\mathbb{N}$ via primitive Pythagorean triples and quadratic-residue obstructions modulo $8$; it does not formulate or assert the vanishing of a $2$-Selmer or Galois cohomology group.
- **Formal Dirichlet-series invariance & multiplicative valuation normalization:** In Mathlib, `WeierstrassCurve.LFunction` is a **formal arithmetic function** (formal Dirichlet series built from local Euler polynomials `WeierstrassCurve.localPolynomial`); analytic continuation, functional equations, and the Birch–Swinnerton-Dyer conjecture are separate concerns. In `LocalPolynomial`, the unramified-at-$2$ DVR hypothesis uses Mathlib's **multiplicative valuation normalization**, where $v(x) = 1$ means $x$ is a unit and $v(x) < 1$ means $x$ lies in the maximal ideal $\mathfrak{m}_R$ (so the condition $v(2) = 1 \lor (\forall x \in K,\, v(x) < 1 \implies v(x) \le v(2))$ states that $2$ is either a unit or a uniformizer of $R$).
- **Related Lean formalizations:** Independent Lean formalizations of classical congruent-number descent results exist in the community (including `yachi/lean-playground`, `Genocchi.lean`). This package provides a self-contained Mathlib-native library integrating Fermat–Genocchi descent with DVR local-polynomial and formal $L$-function invariance over `WeierstrassCurve`.

## Module Structure & Public API (`namespace CongruentNumber`)

| Module | Public Declaration | Statement / Role |
| :--- | :--- | :--- |
| `Basic` | `congCurve (n : ℕ) : WeierstrassCurve ℚ` | Shared curve $E_n : y^2 = x^3 - n^2 x$ with $\Delta = 64 n^6$, $c_4 = 48 n^2$, $c_4^3 = 1728 \Delta$. |
| `Basic` | `IsFermatGenocchi (d : ℕ) : Prop` | $d = 1 \lor d = 2 \lor (d\text{ prime} \land d \equiv 3 \pmod 8) \lor (\exists p\text{ prime},\, p \equiv 5 \pmod 8 \land d = 2p)$. |
| `LocalPolynomial` | `localPolynomial_eq_of_variableChange` | For any char-$0$ DVR $R$ where $2$ is a unit or uniformizer and any $j = 1728$ curve $W_1$ with $W_2 = C \cdot W_1$, $W_1.\mathrm{localPolynomial}\, R = W_2.\mathrm{localPolynomial}\, R$. |
| `SquareStripping` | `pointAddEquiv_of_sq_mul` | Explicit `AddEquiv` $E_n(\mathbb{Q}) \simeq_+ E_d(\mathbb{Q})$ via $(x, y) \mapsto (x/b^2, y/b^3)$ when $b \ne 0$ and $b^2 d = n$. |
| `SquareStripping` | `lFunction_eq_of_sq_mul` | Formal Dirichlet-series invariance $E_n.\mathrm{LFunction} = E_d.\mathrm{LFunction}$ when $n \ne 0$, $b \ne 0$, $b^2 d = n$. |
| `SquareStripping` | `sq_mul_squarefree_invariance` | Every $n \ne 0$ factors as $n = b^2 d$ with `Squarefree d`, identical formal `LFunction`, and $E_n(\mathbb{Q}) \simeq_+ E_d(\mathbb{Q})$. |
| `FermatGenocchi` | `no_congruent_squares` | Fermat–Genocchi descent: no coprime $u, v, w, z \in \mathbb{N}$ ($w > 0$) satisfy $u^2 + d w^2 = z^2$ and $z^2 + d w^2 = v^2$ for `IsFermatGenocchi d`. |
| `FermatGenocchi` | `two_nsmul_eq_zero_of_no_congruent_squares` | Multiplication-by-two bridge from non-existence of congruent squares to $\forall P \in E_d(\mathbb{Q}),\, 2 \cdot P = 0$. |
| `FermatGenocchi` | `two_nsmul_eq_zero_of_fermat_genocchi` | Every rational point $P \in E_d(\mathbb{Q})$ satisfies $2 \cdot P = 0$ for all four Fermat–Genocchi families. |
| `Consequences` | `two_nsmul_eq_zero_of_sq_mul_fermat_genocchi` | Combined corollary: for every $n = b^2 d$ ($b \ne 0$) with `IsFermatGenocchi d`, every $P \in E_n(\mathbb{Q})$ satisfies $2 \cdot P = 0$. |

## Build & Verification

Pinned to `leanprover/lean4:v4.33.1` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`:

```bash
lake exe cache get
lake build CongruentNumber
lake env leanchecker CongruentNumber
```

All 8 principal public theorems depend strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`, `admit`, `native_decide`, or custom axioms.

## References

- **Fermat, P. de (1640 / 1670).** *Observations sur Diophante*, Observation 45 (infinite descent proving $1$ is not a congruent number; published posthumously in *Diophanti Alexandrini Arithmeticorum Libri Sex*, Toulouse, 1670).
- **Genocchi, A. (1855).** *Note sur la théorie des résidus quadratiques.* Mémoires couronnés et mémoires des savants étrangers, Académie Royale de Belgique, **25** (extending Fermat's descent to prime $p \equiv 3 \pmod 8$ and $2p$ with prime $p \equiv 5 \pmod 8$).
- **Tunnell, J. B. (1983).** *A classical Diophantine problem and modular forms of weight $3/2$.* Inventiones Mathematicae, **72**(2), 323–334.
- **Koblitz, N. (1993).** *Introduction to Elliptic Curves and Modular Forms* (2nd ed.). Graduate Texts in Mathematics, Vol. 97, Springer-Verlag, New York (Chapter I).
- **Silverman, J. H. (2009).** *The Arithmetic of Elliptic Curves* (2nd ed.). Graduate Texts in Mathematics, Vol. 106, Springer-Verlag, New York (Chapters III & VII).

## AI-Assistance Disclosure

This Lean 4 library and documentation were developed with AI assistance and mechanically verified by the Lean 4 kernel (`v4.33.1`) and `leanchecker` using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
