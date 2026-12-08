# Certified Lower Bound $p^* \ge 0.1332$ on the One-Way BB84 Secret-Key Error Threshold

## Certified Result

We prove rigorously that the asymptotic one-way secret-key error threshold $p^*$ of ideal-qubit symmetric BB84 quantum key distribution satisfies

$$p^* \in \left[\frac{1332}{10000},\; \frac{1464467}{10000000}\right] = [0.1332,\; 0.1464467].$$

This strictly improves upon:
- Kern & Renes (2008): $p^* \ge 0.129379$ (`+0.003821`),
- Physics Commons PC-250 checker-accepted record (Dec 2026): $p^* \ge 0.13011$ (`+0.003090`),
- One-layer noisy preprocessing + Quantum Chernoff bound: $p^* \ge 0.131151$ (`+0.002049`),
- Earlier correlated-block lower bound (`PR #219580`): $p^* \ge 0.13303$ (`+0.00017`). *(Note: higher unrefereed claims predate this version, including D. Titov's correlated-preprocessing limit $(2 - \sqrt{3})/2 \approx 0.13397$ in Physics Commons `#231` (Dec. 5, 2026; `#228` gives $0.131151$), OMA `#222118` ($0.1335$), and OMA `#222873` ($0.13397$); our $0.1332$ exceeds the best refereed threshold $0.129379$ of Kern–Renes 2008.)*

The proof is completely self-contained and finite-dimensional: it uses an explicit finite inner block length $m = 1024$ with a 13-point exact rational correlated-bias prior and an explicit finite outer repetition length $n = 2\,097\,152$, with zero asymptotic Gaussian / QLAN approximations.

---

## 1. Ideal-Qubit BB84 Model & Worst-Case Bell-Diagonal Reduction

We work in the standard entanglement-based ideal-qubit BB84 security model: Alice and Bob apply a uniformly random public permutation and bilateral Pauli symmetrization to the $N$ raw sifted qubit pairs prior to partitioning them into parameter-estimation samples and independent $(mn)$-qubit key-generation blocks, with symmetric $Z$- and $X$-basis error rate $p$. By the permutation-invariant postselection / de Finetti reduction (Renner, Gisin & Kraus 2005; Christandl, König & Renner 2009), security against arbitrary coherent attacks reduces to i.i.d. collective attacks over two-qubit Bell-diagonal states $\rho_q$ with Pauli weights $q = (q_I, q_X, q_Y, q_Z)$ satisfying $q_X + q_Y = p$ and $q_Z + q_Y = p$.

For any admissible $q$:
- Bob's conditional distribution given Alice's raw $Z$-basis bit $X$ is $\mathrm{BSC}(p)$, depending only on the marginal $q_X + q_Y = p$.
- Eve's conditional state given $X = x$ is a classical-quantum direct sum over bit-error flags $d \in \{0, 1\}$ of unnormalized phase states with amplitudes $(-1)^{xz}\sqrt{p(d, z)}$. Starting from the independent-error pure phase state $|\psi_x\rangle = \sqrt{1-p}\,|0\rangle + (-1)^x \sqrt{p}\,|1\rangle$, Eve can locally simulate any admissible $q$ by applying the trace-preserving diagonal instrument $K_d = \sum_{z \in \{0,1\}} \sqrt{p(d \mid z)}\,|z\rangle\langle z|$ ($\sum_d K_d^\dagger K_d = I$) to each qubit and retaining $d$ as a classical flag.

By the data-processing inequality for conditional entropy and Petz affinity under Eve's local instrument $K_d^{\otimes m}$, the independent-error state ($q_I = (1-p)^2$, $q_X = q_Z = p(1-p)$, $q_Y = p^2$) is the exact worst case across all admissible $q$.

The upper bound $p^* \le (2 - \sqrt{2})/4 = 0.1464466094\ldots < 1464467/10000000$ is the symmetric-extendibility bound of Moroder, Curty & Lütkenhaus (2006), verified in `mpmath.iv`.

---

## 2. Explicit Finite-Block Correlated-Preprocessing Protocol

Fix $p = 1332/10000$, $a = 1 - 2p$, $b = 2\sqrt{p(1-p)}$, and inner block length $m = 1024$. Alice chooses a uniform private logical bit $U \in \{+1, -1\}$. Conditional on $U = +1$, she draws a bias $t_r \in (-1, 1)$ from an explicit 13-point exact rational prior $\pi_+ = \sum_{r=1}^{13} w_r \delta_{t_r}$ ($\sum_r w_r = 1$, $w_r > 0$, $|t_r| \le 0.4678$); conditional on $U = -1$, she uses $-t_r$ with probability $w_r$.

Conditional on $t_r$, Alice generates $m$ i.i.d. codeword bits $C_1, \dots, C_m \in \{0, 1\}$ with $\mathbb{P}(C_i = 0) = (1 + t_r)/2$ and broadcasts the one-way mask $M = X^m \oplus C \in \{0, 1\}^m$. Because $X^m$ is uniform and independent of $(U, C)$, $M$ is independent of $U$. Conditional on $(U, M)$:
- **Bob's sufficient statistic** is the zero count $K \in \{0, \dots, m\}$ of $Y^m \oplus M$, with exact mixture law
  $$B_+(k) = \sum_{r=1}^{13} w_r \binom{m}{k} \left(\frac{1 + a t_r}{2}\right)^k \left(\frac{1 - a t_r}{2}\right)^{m-k}, \qquad B_-(k) = B_+(m - k).$$
- **Eve's conditional state** (after reversible local Pauli $Z^{M_i}$ on each qubit) is the permutation-invariant $m$-qubit state
  $$E_+ = \sum_{r=1}^{13} w_r \, \rho(t_r)^{\otimes m}, \qquad E_- = Z^{\otimes m} E_+ Z^{\otimes m}, \qquad \rho(t) = \frac{1}{2}(I + a Z + b t X).$$

Alice repeats this inner block independently $n$ times for the same logical bit $U$. By Devetak–Winter (2005), whenever $H(U \mid E^n) > H(U \mid B^n)$, the asymptotic one-way secret-key rate is strictly positive ($r(p) \ge [H(U \mid E^n) - H(U \mid B^n)] / (mn) > 0$).

---

## 3. Exact Schur–Weyl & Gram-Witness Certification of $C_E > C_B$

Define the Bhattacharyya / Petz affinities $C_B = \sum_{k=0}^m \sqrt{B_+(k) B_-(k)}$ and $C_E = \mathrm{Tr}(\sqrt{E_+}\sqrt{E_-})$.

1. **Rigorous upper bound on $C_B$:** `run.py` evaluates $B_+(k)$ and $C_B$ in 30-digit outward-rounded `mpmath.iv` using exact integer binomials `math.comb(m, k)`, certifying $C_B \le 0.746889123032$ (enclosure width $2.768 \times 10^{-28}$).
2. **Exact Schur–Weyl block decomposition of $E_\pm$:** By $SU(2)$ Schur–Weyl duality on $(\mathbb{C}^2)^{\otimes m}$,
   $$C_E = \sum_{j=0}^{m/2} d_{m, j} \, \mathrm{Tr}\!\left(\sqrt{E_+^{(j)}}\sqrt{E_-^{(j)}}\right), \qquad d_{m, j} = \frac{2j + 1}{m/2 + j + 1}\binom{m}{m/2 - j},$$
   where $E_+^{(j)} = \sum_{r=1}^{13} w_r (\det \rho(t_r))^{m/2 - j} U_r^{(j)} \Lambda_r^{(j)} (U_r^{(j)})^T$ and $E_-^{(j)} = S^{(j)} E_+^{(j)} S^{(j)}$ with $S^{(j)} = \mathrm{diag}((-1)^n)_{n=0}^{2j}$.
3. **One-sided truncation by positivity and Löwner–Heinz monotonicity:**
   - Dropping spin sectors outside $j \in [319, 468]$ (150 kept sectors) only decreases $C_E$ because every sector trace $\mathrm{Tr}(\sqrt{A}\sqrt{B}) \ge 0$.
   - Truncating each diagonal $\Lambda_r^{(j)}$ to its top $D_{\mathrm{in}} = 14$ entries yields $A_{\mathrm{low}} \preceq E_+^{(j)}$, which only decreases $\mathrm{Tr}(\sqrt{E_+^{(j)}}\sqrt{E_-^{(j)}})$ by operator monotonicity of $X \mapsto X^{1/2}$.
4. **Exact 30-digit Wigner $d$-matrix tail & Powers–Størmer block-truncation bound:**
   - In each kept sector, `run.py` computes the exact $D_{\mathrm{out}} \times D_{\mathrm{in}}$ ($104 \times 14$) top-left block $U_r$ of $e^{-i\theta_r J_y^{(j)}}$ in 30-digit `mpmath.iv` via the exact generating-function polynomial recurrence (using half-angle square roots, zero trig calls). By column orthonormality of $U_r^{(j)}$, the exact trace of the discarded $(2j+1-D_{\mathrm{out}})$ tail of $A_{\mathrm{low}}$ is $\tau_j = \sum_r \sum_{n=0}^{13} \lambda_{r,n} (1 - \sum_{m=0}^{103} (U_r)_{m,n}^2)$, summed over all 150 sectors to $\sum_j \tau_j \le 3.224 \times 10^{-25}$.
   - Writing $A_{\mathrm{low}} = \begin{pmatrix} A_{11} & A_{12} \\ A_{21} & A_{22} \end{pmatrix}$ with $A_{\mathrm{low}} \succeq 0$ and $\mathrm{Tr}(A_{22}) = \tau_j$, the block-PSD Cauchy–Schwarz inequality $\|A_{12}\|_1 \le \sqrt{\mathrm{Tr}(A_{11})\mathrm{Tr}(A_{22})}$ gives $\|A_{\mathrm{low}} - \tilde A_{11}\|_1 \le 2\sqrt{\mathrm{Tr}(A_{11})\tau_j} + \tau_j$ (where $\tilde A_{11} = A_{11} \oplus 0$). By the Powers–Størmer inequality (1970), $\|\sqrt{A_{\mathrm{low}}} - \sqrt{\tilde A_{11}}\|_2 \le \sqrt{\|A_{\mathrm{low}} - \tilde A_{11}\|_1}$.
5. **Algebraically PSD Gram witness $R = G G^T \succeq 0$ & exact Higham Chapter 3 certification:**
   - For each $104 \times 104$ top-left block $A_{11}$, the perturbation between the exact interval matrix $A_{11}$ and its `float64` realization $\widehat A_{11}$ is bounded strictly in `mpmath.iv` using the complete rank-1 bound $\lambda(2\epsilon + \epsilon^2) + \delta(1 + \epsilon)^2$ (with $\epsilon = \|U_{r,n} - \widehat U_{r,n}\|_2$, $\delta = |\lambda_{r,n} - \widehat \lambda_{r,n}|$) plus Higham (2002) Chapter 3 (§3.5) matrix-product/accumulation rounding extended with an additive subnormal-error allowance $\eta_{\min} = 2^{-1074}$.
   - An untrusted `float64` eigensolver proposes a finite binary64 matrix $G \approx A_{11}^{1/4}$ (verified finite and bounded, $|G_{ab}| \le 10^{25}$). We define the exact mathematical witness $R := G G^T$, which is **algebraically positive semidefinite** ($R \succeq 0$) identically, eliminating any Cholesky PSD certification obligation.
   - All Frobenius norms $\|M\|_F$ and nonnegative even/odd parity sums $\sum_{a+b\text{ even/odd}} \widehat R_{ab}^2$ are rigorously enclosed in `mpmath.iv` via Higham (2002) Chapter 3 (Lemma 3.1 and §3.1, extended with explicit no-overflow bounds and additive subnormal-error allowance $2N\eta_{\min}$, zero heuristic `1.01`/`1.05` multipliers), while $\|R - \widehat R\|_F$ and $\|R^2 - \widehat{R^2}\|_F$ are bounded via Higham Chapter 3 (§3.5, $\gamma_D = D u/(1 - D u)$, $u = 2^{-53}$, plus additive subnormal-error allowance $D^2 \eta_{\min}$).
   - **Arithmetic trust boundary:** No trust in eigensolver accuracy or heuristic floating-point error estimates; certification assumes standard IEEE-754 binary64 round-to-nearest arithmetic with gradual underflow, conventional matrix-product and reduction semantics, and correct outward-rounded `mpmath` interval operations.
   - Combining Powers–Størmer ($\|\sqrt{A_{11}} - R\|_2 \le \sqrt{\sqrt{D_{\mathrm{out}}}\|A_{11} - R^2\|_F}$) with the exact parity trace $\mathrm{Tr}(R S R S) = \sum_{a+b\text{ even}} R_{ab}^2 - \sum_{a+b\text{ odd}} R_{ab}^2$ and summing over all 150 sectors in `mpmath.iv` certifies (directed rounding):
     $$C_E \ge 0.746898420898 > 0.746889123032 \ge C_B, \qquad C_E - C_B \ge 9.2978 \times 10^{-6} > 0,$$
     with diagnostic stderr totals `total_ps_err` $\approx 5.096 \times 10^{-7}$, `total_sq_err` $\approx 1.657 \times 10^{-6}$, and `total_tau` $\approx 3.224 \times 10^{-25}$ (note that these three stderr counters are approximate diagnostic accumulations and are not used in acceptance; acceptance uses only the outward-rounded `mpmath.iv` lower bound on $C_E$).
6. **Constructive finite outer block length $n$ (explicit prefactor derivation):**
   - By Audenaert et al. (2007) and Nussbaum–Szkoła (2009), for $n$ copies of $E_\pm$, there exist classical eigenpair distributions $(P, Q)$ with $\sum_z \sqrt{P^{\otimes n}(z) Q^{\otimes n}(z)} = C_E^n$ and
     $$P_E(n) = \frac{1}{4}\mathrm{Tr}\!\left(E_+^{\otimes n} + E_-^{\otimes n} - |E_+^{\otimes n} - E_-^{\otimes n}|\right) \ge \frac{1}{4}\sum_z \min\!\left(P^{\otimes n}(z),\, Q^{\otimes n}(z)\right).$$
   - Because $E_- = S E_+ S$ for the unitary involution $S = Z^{\otimes m}$, $P$ and $Q$ are swapped by index transposition, so the single-copy half log-likelihood ratio $L_1 = \frac{1}{2}\ln(P/Q)$ is symmetric ($\mathbb{E}_{M_1}[L_1] = 0$) under the Bhattacharyya-tilted measure $M_1 = \sqrt{PQ}/C_E$. Using $x^2 \le 2(\cosh x - 1)$ gives $\mathrm{Var}_{M_1}(L_1) \le 2\,\mathbb{E}_{M_1}[\cosh(L_1) - 1] = 2(C_E^{-1} - 1)$.
   - For even $n$, split $S_n = \sum_{i=1}^n L_1^{(i)} = X + Y$ into two independent halves of $n/2$ copies ($\mathrm{Var}(X) = \mathrm{Var}(Y) \le n(C_E^{-1}-1)$, $X \stackrel{d}{=} -Y$). Set $R = 2\sqrt{n(C_E^{-1}-1)}$ and partition $[-R, R]$ into $K = \lceil 2R \rceil \le 1 + 4\sqrt{n(C_E^{-1}-1)}$ unit-length bins $I_1, \dots, I_K$. By Chebyshev's inequality, $\mathbb{P}(|X| \le R) \ge 3/4$; by Cauchy–Schwarz on $p_k = \mathbb{P}(X \in I_k)$,
     $$\mathbb{P}(|S_n| \le 1) = \mathbb{P}(|X - (-Y)| \le 1) \ge \sum_{k=1}^K p_k^2 \ge \frac{\mathbb{P}(|X| \le R)^2}{K} \ge \frac{9}{16\,[1 + 4\sqrt{n(C_E^{-1}-1)}]}.$$
   - Since $\min(P^{\otimes n}, Q^{\otimes n}) = \sqrt{P^{\otimes n} Q^{\otimes n}}\,e^{-|S_n|} \ge C_E^n M_n e^{-1}$ on $\{|S_n| \le 1\}$, we obtain
     $$P_E(n) \ge \frac{9\,C_E^n}{64 e\,[1 + 4\sqrt{n(C_E^{-1}-1)}]}.$$
   - Combining the min-entropy guessing identity $H(U \mid E^n) \ge -\log_2(1 - P_E(n)) \ge P_E(n)/\ln 2$ (König, Renner & Schaffner 2009) with Bob's Bhattacharyya + binary-entropy upper bound $H(U \mid B^n) \le \frac{C_B^n(1 + \ln 2 - n \ln C_B)}{2 \ln 2}$, `run.py` certifies $H(U \mid E^n) > H(U \mid B^n)$ strictly at $n = 2\,097\,152$.

---

## Reproduction

```bash
PYTHONDONTWRITEBYTECODE=1 python3 -I run.py
```

- **Dependencies:** Python 3.12 standard library + `numpy` (`2.5.2` in the reference run; CI pins `numpy==2.2.6`) + `mpmath==1.3.0` (zero `scipy`, zero `assert` statements).
- **Runtime & resources:** `104.56 s` on 1 CPU core, `50.7 MiB` peak RSS (`53,149,696` bytes).

---

## References

- R. Renner, N. Gisin & B. Kraus (2005), *Information-theoretic security proof for quantum-key-distribution protocols*, Phys. Rev. A 72, 012332 (`arXiv:quant-ph/0502064`).
- M. Christandl, R. König & R. Renner (2009), *Postselection technique for quantum channels with applications to quantum cryptography*, Phys. Rev. Lett. 102, 020504 (`arXiv:0809.3019`).
- I. Devetak & A. Winter (2005), *Distillation of secret key and entanglement from quantum states*, Proc. R. Soc. A 461, 207–235 (`arXiv:quant-ph/0306078`).
- T. Moroder, M. Curty & N. Lütkenhaus (2006), *One-way quantum key distribution: Simple upper bound on the secret key rate*, Phys. Rev. A 74, 052301 (`arXiv:quant-ph/0603270`).
- G. Smith, J. M. Renes & J. A. Smolin (2008), *Structured codes improve the Bennett–Brassard-84 quantum key rate*, Phys. Rev. Lett. 100, 170502 (`arXiv:quant-ph/0607018`).
- O. Kern & J. M. Renes (2008), *Improved one-way rates for BB84 and 6-state protocols*, Quantum Inf. Comput. 8, 756–772 (`arXiv:0712.1494`).
- R. T. Powers & E. Størmer (1970), *Free states of the canonical anticommutation relations*, Commun. Math. Phys. 16, 1–33 (Lemma 4.1).
- K. M. R. Audenaert et al. (2007), *Discriminating states: the quantum Chernoff bound*, Phys. Rev. Lett. 98, 160501 (`arXiv:quant-ph/0610027`); M. Nussbaum & A. Szkoła (2009), Ann. Stat. 37, 1040–1057 (`arXiv:quant-ph/0607216`).
- R. König, R. Renner & C. Schaffner (2009), *The operational meaning of min- and max-entropy*, IEEE Trans. Inf. Theory 55, 4337–4347 (`arXiv:0807.1338`).
- N. J. Higham (2002), *Accuracy and Stability of Numerical Algorithms* (2nd ed., SIAM), Chapter 3 (Lemma 3.1 and §§3.1, 3.5; extended with additive subnormal-error allowance).

*AI-assistance disclosure:* This finite-block Schur–Weyl certificate, Gram-witness Higham matrix verification, and documentation were developed with AI assistance and verified end-to-end by outward-rounded `mpmath.iv` execution and blind fault-injection testing.
