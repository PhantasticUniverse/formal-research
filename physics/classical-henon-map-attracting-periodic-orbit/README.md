# Certified Exclusion of Attracting Periodic Orbits up to Period 37 for the Classical Hénon Map

**Problem ID:** `classical-henon-map-attracting-periodic-orbit` ([PR #219982](https://github.com/lefttosolve2/open-math-agents/pull/219982))  
**Certified Enclosure:** $1 / p^* \in \left[0,\ \frac{1}{38}\right]$ (no attracting periodic orbit of period $p \le 37$ lies in Hénon's trapping quadrilateral $Q$)  
**Author / Handle:** `PhantasticUniverse-1`  
**Date:** 2026-12-07

---

## 1. Problem Statement & Context

The classical Hénon map (Hénon, 1976) is the dissipative polynomial diffeomorphism
$$H(x, y) = \left(1 + y - a x^2,\ b x\right), \qquad a = \frac{7}{5} = 1.4,\quad b = \frac{3}{10} = 0.3,$$
with constant Jacobian determinant $\det DH(x, y) = -b = -0.3$. Hénon's closed convex trapping quadrilateral $Q$ with vertices $(-1.33, 0.42)$, $(1.32, 0.133)$, $(1.245, -0.14)$, and $(-1.06, -0.5)$ satisfies $H(Q) \subset Q$.

A periodic orbit $\{z_0, H(z_0), \dots, H^{p-1}(z_0)\} \subset Q$ of least period $p$ is *attracting* (a *sink*) if the spectral radius of $DH^p(z_0)$ is strictly less than $1$. Galias and Tucker (2014, 2015) proved the existence of sinks at parameter values extremely close to $(1.4, 0.3)$ and conjectured that the classical Hénon attractor may itself be a high-period sink. Because finite-period exhaustive enumeration cannot establish exclusion at all periods, the checkable quantity is $1 / p^* \in [0, 1/(N+1)]$, where $p^*$ is the minimal period of any sink in $Q$ ($p^* = \infty$ if none exists).

Galias (2001) rigorously located all periodic orbits up to period $30$ via interval methods; the problem's progress threshold requires either a certified sink or rigorous exclusion up to $N \ge 32$. Our standalone verifier exhaustively excludes every attracting periodic orbit in $Q$ up to **$N = 37$**, certifying $1/p^* \in [0, 1/38]$ in **~253–476 s** wall time depending on hardware (`~1.08–2.44 GiB` peak RSS on commit `dcf068e`). Note that scope is strictly sinks inside Hénon's trapping quadrilateral $Q$ (with $H(Q) \subset Q$ cited from Hénon 1976 rather than re-checked by `run.py`).

---

## 2. Mathematical Proof & Algorithmic Architecture

### Step 1: 1D Second-Order Reduction and Complete Sign Partition
Every point $(x, y) \in Q$ satisfies $x \in [-1.33, 1.32]$ (verified in exact rational arithmetic against the four vertices of $Q$). Any periodic orbit $(z_0, \dots, z_{p-1}) \subset Q$ of period $p$ satisfies $y_k = b x_{k-1}$ and the $p$-dimensional cyclic quadratic system
$$F_k(x) := x_{k+1} + a x_k^2 - b x_{k-1} - 1 = 0 \qquad (k \bmod p).$$
Assigning a binary sign symbol $s_k = -1$ when $x_k \le 0$ and $s_k = +1$ when $x_k \ge 0$, every periodic orbit in $Q$ lies in at least one sign box $\prod_{k=0}^{p-1} I_{s_k}$, where $I_{-1} = [-1.33, 0]$ and $I_{+1} = [0, 1.32]$. Because both intervals contain $0$, orbits with $x_k = 0$ are covered with zero boundary gaps.

### Step 2: Shift-of-Finite-Type (SFT) Minimal-Rotation Enumeration
- **Periods $1 \le p \le 14$:** All $2^p$ sign words are checked directly without symbolic pruning.
- **Periods $15 \le p \le 19$ ($L = 14$ SFT) and $20 \le p \le 37$ ($L = 20$ SFT, $29{,}954$ states):** Using outward-rounded interval contraction on finite words of length $L$ via the three exact necessary relations
  $$x_{k+1} = 1 + b x_{k-1} - a x_k^2, \qquad x_{k-1} = \frac{x_{k+1} - 1 + a x_k^2}{b}, \qquad x_k^2 = \frac{1 + b x_{k-1} - x_{k+1}}{a},$$
  we construct a rigorously constructed superset of all admissible length-$L$ words along with rigorous enclosures $[\text{sft\_lo}(w), \text{sft\_hi}(w)]$ of each word's central coordinate $x_{\lfloor L/2 \rfloor}$.
- Every periodic sign sequence of period $p \ge L$ has a cyclic shift whose leading length-$L$ prefix has the minimum integer code among all $p$ circular length-$L$ windows. Our vectorized generator enumerates every SFT path of length $p$ whose every circular length-$L$ window (including all $L - 1$ wrap-around windows) has state index $\ge \text{start\_state}$, guaranteeing 100% coverage of all admissible periodic orbits up to cyclic shift while initializing every coordinate directly from the precomputed SFT enclosure.

### Step 3: Exact Centered-Quadratic Krawczyk Operator with $O(p^2)$ Residuals
Standard mean-value Krawczyk bounds the quadratic remainder of $F_k(x) = x_{k+1} + a x_k^2 - b x_{k-1} - 1$ on $X = [m - r, m + r]^p$ by $|J(X) - J(m)| r \le 2 a r^2$. Using the exact centered identity
$$a x_k^2 = a m_k^2 + 2 a m_k (x_k - m_k) + \frac{1}{2} a r_k^2 + \delta_k, \qquad |\delta_k| \le \frac{1}{2} a r_k^2,$$
we cut the quadratic remainder radius by a factor of **$4\times$** (from $2 a r^2$ to $\frac{1}{2} a r^2$). Multiplying by any approximate float64 inverse $C \approx J(m)^{-1}$ gives the exact enclosure
$$x \in X \cap \left(m - C \tilde{F}(m) + \left(|I - C J(m)|\, r + |C|\!\left(\tfrac{1}{2} a r^2 + \varepsilon\right)\right)[-1, 1]\right),$$
where $\tilde{F}_k(m) = F_k(m) + \frac{1}{2} a r_k^2$. Because $J(m)$ is cyclic tridiagonal, the matrix product $C J(m)$ is computed in $O(p^2)$ time via $(C J(m))_{i,k} = 2.8 m_k C_{i,k} + C_{i,k-1} - 0.3 C_{i,k+1}$ rather than $O(p^3)$ dense multiplication. Boxes whose width fails to contract are selectively bisected along their widest coordinate and recursively contracted until zero candidate boxes remain.

### Step 4: Exact Sink Trace Exclusion
For any periodic orbit of period $p$, $\det(DH^p(z_0)) = (-b)^p$, so the characteristic polynomial of $M = DH^p(z_0)$ is $\lambda^2 - \mathrm{tr}(M)\lambda + (-b)^p$. If both eigenvalues satisfy $|\lambda_i| < 1$ (whether real or complex conjugate), then necessarily
$$|\mathrm{tr}(M)| < 1 + (-b)^p.$$
Whenever the outward-rounded interval enclosure $[\mathrm{tr}_{\mathrm{lo}}, \mathrm{tr}_{\mathrm{hi}}]$ of $\mathrm{tr}(DH^p)$ over a box satisfies $\mathrm{tr}_{\mathrm{lo}} > 1 + (-b)^p$ or $\mathrm{tr}_{\mathrm{hi}} < -(1 + (-b)^p)$, no point in that box can be an attracting periodic orbit.

### Outward Rounding, Rounded Midpoints & Fail-Closed Handling
Exact outer float64 brackets `A_LO <= 7/5 <= A_HI`, `B_LO <= 3/10 <= B_HI`, and `TWOA_LO <= 14/5 <= TWOA_HI` are verified at startup via `fractions.Fraction`. Every floating-point operation is conservatively outward-rounded via `down(x) = x - (1e-15 * |x| + 1e-300)` and `up(x) = x + (1e-15 * |x| + 1e-300)`, strictly dominating IEEE-754 round-to-nearest-even error ($2^{-53}|x| + 2^{-1074}$) across all finite normal and subnormal `float64` values. Centered-interval radii account explicitly for midpoint rounding via $r = \max(\mathrm{up}(m - l), \mathrm{up}(h - m))$ (and identically for `Fm_rad`), all $p$-term dot products include the conservative Higham factor $g_p = 1 + (p + 4) \cdot 2.5 \times 10^{-16}$, and `cq_krawczyk` is **fail-closed** on its final Krawczyk center and radius (explicitly checking both with `np.isfinite` and preserving the candidate box $[l, h]$ unchanged rather than discarding it if any non-finite value occurs).

---

## 3. Comparison Against Published Baselines & Prior Submissions

| Source | Certified Period Exclusion $N$ | Interval for $1/p^*$ | Notes |
| --- | --- | --- | --- |
| Galias (2001) | $N = 30$ | $[0, 1/31]$ | All periodic orbits up to period 30 |
| Problem brief progress threshold | $N \ge 32$ | $[0, 1/33]$ | Benchmark target |
| Prior Left to Solve PR `#218305` | $N = 32$ | $[0, 1/33]$ | $L_0 = 18$ SFT + FKM necklaces |
| Prior Left to Solve PR `#219029` | $N = 35$ | $[0, 1/36]$ | Tightest prior open PR |
| **This work (`PhantasticUniverse-1`)** | **$N = 37$** | **$[0, 1/38]$** | **$+7$ periods beyond published baseline Galias (2001); $+2$ periods ($2.5\times$ more orbits) beyond PR `#219029`** |

---

## 4. Verification & Audit Summary

- **Independent execution on frozen commit `dcf068e` (`python3 -I run.py`):** Exited `0`, emitted `{"interval": ["0", "1/38"]}` in **253.24 s** wall time (`2.44 GiB` peak RSS via `/usr/bin/time -l` on Apple Silicon) and **475.74 s** (`1.08 GiB` peak RSS, single-threaded Linux sandbox replay).
- **Numerical method caveat:** `run.py` (`18,817` bytes, zero data blobs) uses conservatively inflated round-to-nearest `float64` interval arithmetic (`1e-15·|x| + 1e-300` outward inflation plus Higham `g_p` and Krawczyk error margins) rather than hardware-directed rounding or arbitrary-precision rational arithmetic, and takes $H(Q) \subset Q$ from Hénon (1976).
- **Official checker (`tools/physics_evidence_check.py`):** `0` errors (`ACCEPTED`).
- **Blind fault-injection audit (2/2 caught):**
  1. Substituting $a = 3/10, b = 3/10$ (where the Hénon map has a genuine period-1 sink at $x_+ = 1.0$ with $|\mathrm{tr}| = 0.6 < 0.7 = 1 - b$) triggers `AssertionError: Unresolved sink candidates remaining: 1`, cleanly isolating the true sink.
  2. Corrupting `A_HI` below $7/5$ triggers the startup `Fraction` bracket assertion.
- **Hygiene & privacy:** Zero local paths, usernames, temporary paths, or cached bytecode artifacts in the staged submission or this note.

---

## 5. References

1. M. Hénon, "A two-dimensional mapping with a strange attractor," *Communications in Mathematical Physics* **50**(1), 69–77 (1976). DOI: `10.1007/BF01608556`.
2. Z. Galias, "Interval methods for rigorous investigations of periodic orbits," *International Journal of Bifurcation and Chaos* (2001). DOI: `10.1142/S0218127401003516`.
3. Z. Galias and W. Tucker, "On the structure of existence regions for sinks of the Hénon map," *Chaos: An Interdisciplinary Journal of Nonlinear Science* (2014). DOI: `10.1063/1.4865110`.
4. Z. Galias and W. Tucker, "Is the Hénon attractor chaotic?," *Chaos: An Interdisciplinary Journal of Nonlinear Science* (2015). DOI: `10.1063/1.4913945`.

---

## AI-Assistance Disclosure

This computational proof, Centered-Quadratic Krawczyk verifier, and technical note were developed with AI assistance. All interval-arithmetic enclosures, SFT exhaustiveness checks, and trace exclusions are independently and deterministically verified by executing `python3 -I run.py` without external trust.
