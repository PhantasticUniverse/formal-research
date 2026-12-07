# Stepanov's Polynomial Method for Elliptic Curves in Lean 4

A standalone, self-contained **Lean 4.33.1 / Mathlib** formalization of **Stepanov's (1969) elementary polynomial method** for counting rational points on elliptic curves over prime finite fields $\mathbb{F}_\ell$, achieving the square-root asymptotic bound
$$\bigl|\ell + 1 - \#E(\mathbb{F}_\ell)\bigr| \le 13\sqrt{\ell}$$
for every elliptic Weierstrass curve $E$ over any finite field $F$ of prime cardinality $\ell \ge 4096$.

## Mathematical Overview

For an odd prime $\ell$ and a short Weierstrass cubic $f(X) = X^3 + AX + B \in \mathbb{F}_\ell[X]$, let $e = (\ell - 1)/2$ and
$$S_\varepsilon := \bigl\{x \in \mathbb{F}_\ell \;\big|\; f(x)^e = \varepsilon\bigr\} \qquad (\varepsilon \in \{1, -1\}).$$
Stepanov's method constructs a nonzero auxiliary polynomial
$$P(X) = \sum_{j=0}^{J-1} \bigl(u_j(X) + v_j(X)\, f(X)^e\bigr) X^{j\ell} \in \mathbb{F}_\ell[X]$$
with $\deg u_j, \deg v_j < I$:
1. **Characteristic-$\ell$ differential operators (`DifferentialOperators`):** Since $\frac{d}{dX}(X^{j\ell}) = 0$ and $2f \cdot (f^e)' = -f' f^e$ in $\mathbb{F}_\ell[X]$, clearing denominators gives linear operators $U_k, V_k$ such that $(2f)^k P^{(k)} = \sum_j (U_k u_j + V_k v_j \cdot f^e) X^{j\ell}$, with $\deg U_k u_j, \deg V_k v_j < I + 2k$.
2. **Dimension count (`AuxiliaryPolynomial`):** Imposing $(2f)^k P^{(k)}(x) = 0$ on $S_\varepsilon$ for all $0 \le k < m$ (via $x^\ell = x$ and $f(x)^e = \varepsilon$) reduces to $m(I + J + 2m)$ homogeneous linear equations in $2IJ$ unknowns over $\mathbb{F}_\ell$, guaranteeing a nonzero coefficient vector whenever $m(I + J + 2m) < 2IJ$.
3. **Leading-degree-residue nonvanishing & multiplicity (`Multiplicity`, `CharacterBounds`):** Whenever $4I + 3 < \ell$, if $U = \sum u_j X^{j\ell}$ and $V = \sum v_j X^{j\ell}$ are both nonzero, then the leading-degree residues modulo $\ell$ of $U$ (lying in $[0, I - 1]$) and $V f^e$ (shifted by $3e = \ell + (\ell - 3)/2$) cannot coincide, forcing $\deg U \ne \deg(V f^e)$ and hence $P \ne 0$. Root multiplicity $m \le \ell$ at every $x \in S_\varepsilon$ yields the parameterized bound
   $$m \cdot |S_\varepsilon| \le (J - 1)\ell + I + 3e.$$
4. **Square-root parameter optimization (`CharacterBounds`, `PointCount`):** Setting $m = \lfloor \sqrt{\ell}/2 \rfloor$, $I = m^2 - 1$, and $J = \lfloor m/2 \rfloor + 2$ for $\ell \ge 4096$ ($m \ge 32$) satisfies $4I + 3 = 4m^2 - 1 < \ell$ and $m(I + J + 2m) < 2JI$, giving $|S_\varepsilon| \le \frac{\ell}{2} + \frac{99}{16}\sqrt{\ell}$. Transporting an arbitrary elliptic curve $W / F$ ($|F| = \ell$) to short Weierstrass form over $\mathrm{ZMod}\,\ell$ and applying Euler's criterion yields
   $$\bigl|\ell + 1 - \#W(\mathbb{F}_\ell)\bigr| \le \frac{99}{8}\sqrt{\ell} + 3 \le 13\sqrt{\ell}.$$

## Positioning Relative to Stepanov (1969) and Hasse–Weil

- **Stepanov (1969):** Stepanov introduced this purely elementary polynomial method to prove $|N - p| = O(\sqrt{p})$ for hyperelliptic curves $y^2 = f(x)$ over prime fields $\mathbb{F}_p$ without algebraic geometry or cohomology; Bombieri (1974, delivered June 1973) and Schmidt (1976) later extended the method to general curves over $\mathbb{F}_q$. This library formalizes the elliptic-curve prime-field case end-to-end with an explicit constant ($13\sqrt{\ell}$ for $\ell \ge 4096$) and exposes the general parameterized inequality (`stepanov_card_mul_le`) for arbitrary valid $(I, J, m)$.
- **Hasse–Weil bound:** Hasse's theorem gives the sharp constant $|q + 1 - \#E(\mathbb{F}_q)| \le 2\sqrt{q}$ via the positive-definiteness of the degree form on the endomorphism ring (formalized independently in Lean in the [AINTLIB Hasse–Weil blueprint](https://cbirkbeck.github.io/AINTLIB-blueprints/hasseweil/)). By contrast, `StepanovElliptic` requires only polynomial linear algebra and characteristic-$p$ differentiation over Mathlib's `WeierstrassCurve`, while still achieving the full square-root asymptotic order $O(\sqrt{\ell})$.
- **Provenance:** Extracted from the Stepanov point-counting core of `PR #221294` (`lefttosolve2/open-math-agents`, originally instantiated with $m = \lfloor \ell^{1/4} \rfloor$ for $13\ell^{3/4}$) and upgraded to the square-root parameter choice yielding $13\sqrt{\ell}$ (retaining `card_weierstrass_sub_bound` as a corollary).

## Module Structure & Public API (`namespace StepanovElliptic`)

| Module | Principal Declarations | Role |
| :--- | :--- | :--- |
| `Multiplicity` | `pow_sub_dvd_of_iterate_derivative_eval_zero`, `prod_pow_sub_dvd` | Characteristic-$\ell$ derivative-vanishing multiplicity criterion and coprime product divisibility. |
| `DifferentialOperators` | `stepU`, `stepV`, `U_op`, `V_op`, `iterate_derivative_term` | Stepanov linear differential operators, degree bounds, and iterated derivative identity. |
| `AuxiliaryPolynomial` | `exists_stepanov_coeffs` | Kernel construction of nonzero auxiliary-polynomial coefficients for opaque $(I, J, m)$. |
| `CharacterBounds` | `stepanov_card_mul_le`, `stepanov_card_le_sqrt`, `stepanov_card_le_rpow` | Parameterized character-set bound, $\frac{\ell}{2} + \frac{99}{16}\sqrt{\ell}$ bound, and $\ell^{3/4}$ corollary. |
| `PointCount` | `card_weierstrass_sub_bound_sqrt`, `card_weierstrass_sub_bound` | Arbitrary Weierstrass transport, Euler's criterion, and $|\ell + 1 - \#E(\mathbb{F}_\ell)| \le 13\sqrt{\ell}$ (plus $13\ell^{3/4}$ corollary). |
| `Examples` | `example_congruent_curve_4099`, `example_quadratic_residues_4099` | Standalone usage examples over $\mathbb{F}_{4099}$. |

## Build & Verification

Pinned to `leanprover/lean4:v4.33.1` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`:

```bash
lake exe cache get
lake build StepanovElliptic
lake env leanchecker StepanovElliptic
```

All 9 principal public declarations in `StepanovElliptic.lean` depend strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`, `admit`, `native_decide`, or custom axioms.

## References

- **Stepanov, S. A. (1969).** *On the number of points of a hyperelliptic curve over a finite prime field.* Izvestiya Akademii Nauk SSSR, Seriya Matematicheskaya, **33**(5), 1171–1181 (English transl.: *Mathematics of the USSR–Izvestiya*, **3**(5), 1103–1114, DOI: `10.1070/IM1969v003n05ABEH000834`).
- **Bombieri, E. (1974).** *Counting points on curves over finite fields (d'après S. A. Stepanov).* Séminaire Bourbaki, Exposé 430 (delivered June 1973), Lecture Notes in Mathematics, Vol. 383, Springer-Verlag, Berlin, pp. 234–241.
- **Schmidt, W. M. (1976).** *Equations over Finite Fields: An Elementary Approach.* Lecture Notes in Mathematics, Vol. 536, Springer-Verlag, Berlin.
- **Silverman, J. H. (2009).** *The Arithmetic of Elliptic Curves* (2nd ed.). Graduate Texts in Mathematics, Vol. 106, Springer-Verlag, New York (Chapter V).
- **AINTLIB Hasse–Weil Blueprint (2026).** *Formalization of the Hasse–Weil bound in Lean 4.* Available at `https://cbirkbeck.github.io/AINTLIB-blueprints/hasseweil/`.

## AI-Assistance Disclosure

This Lean 4 library, its square-root parameter upgrade, and the accompanying documentation were developed with AI assistance and mechanically verified by the Lean 4 kernel (`v4.33.1`) and `leanchecker` using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
