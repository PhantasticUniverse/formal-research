# The Fermat 114 join profile and what its quotient forgets

**Verdict.** The signed-profile identity in [TBI's join calculation, §4](https://github.com/theblobinc/Witness-State-Theory/blob/8899a7b6276097d487eda85be5a8a9641e87622b/labs/wst-hodge-lab/docs/FERMAT-114-JOIN-REALIZATION-20261231.md) holds with the stated sign and scalar. There is an integral certificate after multiplying the rational difference by 18, and 18 is minimal. The full vector comparison has a stronger obstruction. **Even arbitrary cyclotomic linear combinations of the join orbit profiles cannot give a nonzero multiple of the marked fourfold profile.** The quotient discards this distinction. The [geometric join argument](https://github.com/theblobinc/Witness-State-Theory/blob/8899a7b6276097d487eda85be5a8a9641e87622b/labs/wst-hodge-lab/docs/FERMAT114-EXPLICIT-JOIN-PAIRING-20261231.md) is a separate question.

## 1. Conventions

Let $d=114$, $U=(\mathbf Z/d)^\times$, $K=\mathbf Q(\zeta_d)$, $\gamma=\zeta_d^{38}-\zeta_d^{76}$ and $\chi(u)=1$ for $u\equiv1$ modulo 3, $-1$ otherwise. Use TBI's signed profiles $p(w)=\sum_i e_{w_i}$ with $e_{-j}=-e_j$, $e_{57}=0$ and free basis $e_1,\ldots,e_{56}$. The letter $K$ here denotes the **field**. Denote the integer signed Stickelberger kernel by
$$
 \mathcal L=\ker_{\mathbf Z} S,\qquad S_{u,j}=2[uj]_{114}-114 .
$$
Brackets in the matrix mean least positive residue. Let $Q_{4,\mathbf Z}$ be the integer span of signed profiles of four nonzero letters whose residues sum to 228 after every unit multiplication. Write $Q_4$ for its rational span.

Use the ordered words
$$
 a_0=(1,7,78,79,86,91),\quad a_1=(1,13,43,72,103,110),\quad
 a_2=(1,13,43,80,102,103)
$$
and the sorted TBI join seed $\beta=(1,25,39,43,57,63,68,80,92,102)$. This $\beta$ differs from the twelve-letter carrier used elsewhere. Write $b=p(\beta)$, $\rho=(23,41,64,66,71,77)$ and
$$
 V_w=\sum_{u\in U}\chi(u)p(uw),\qquad
 A=p(1,7,\ldots,109,-19),\qquad B=p(2,8,\ldots,110,-38).
$$
The two progressions have step 6. Direct folding gives
$$
 V_{a_i}=V=8A+2B,\quad V_\beta=6A+6B,\quad
 V_\rho=-V,\quad A\cdot B=0,\quad A^2=B^2=18.
$$
The marking uses $g_0^{76}-g_0^{38}$ with first letter 1. Its profile is $p(c_O)=-\gamma V$ since $\zeta_d^{76u}-\zeta_d^{38u}=-\chi(u)\gamma$. We use $\gamma^2=-3$.

## 2. An integral basis and direct witnesses

Use the following 37 rows in the displayed order.
$$
 R_{2,j}=p(j,j+57,-2j,57)\quad (1\le j\le28),\qquad
 R_{3,j}=p(j,j+38,j+76,-3j)\quad (1\le j\le9).
$$
Each is a balanced four-word. They are the same two families as in the [auxiliary equations](../../AUXILIARIES.md).

**Integral calculation.** The minor of the rows on columns $2,3,\ldots,37,39$ is $+1$. Append $b$ as last row and column 40 as last column. This enlarged minor is $-1$. All 38 rows are killed by $S$, whose rank is 18. Thus the rows with $b$ are a basis of $\mathcal L$, since the inverse of the enlarged minor is integral.

Put $L=2A+B$, $\lambda(v)=2L\cdot v/9$. Every balanced quadruple profile is orthogonal to $L$. For an exhaustive check, group all 6,441 unordered pairs with repetition of residues $1,\ldots,113$ by
$$
 ( [ux]_{114}+[uy]_{114} )_{u\in U}.
$$
There are 6,003 keys. The checker verifies that $L\cdot p(x,y)$ is constant on each key. Every balanced quadruple has the form $(x,y,-r,-s)$ with equal keys for $(x,y),(r,s)$, proving the assertion. Since $L\cdot b=9$, it follows that
$$
 Q_{4,\mathbf Z}=\bigoplus_{j=1}^{28}\mathbf Z R_{2,j}
 \oplus\bigoplus_{j=1}^{9}\mathbf Z R_{3,j},\qquad
 \mathcal L=Q_{4,\mathbf Z}\oplus\mathbf Z b .
$$
In particular $\lambda/2$ gives the integral coordinate on this quotient.

The columns of [witness.csv](witness.csv) after the two row labels give integral expansions in that ordered basis of 37 quadruples for
$$
 18b-V/2,\quad b-p(a_0),\quad b-p(a_1),\quad b-p(a_2),\quad
 b+p(\rho),\quad A-2B .
$$
For example the first column of coefficients consists of
$$
 (14,4,-9,-4,4,18,-13,4,0,5,4,9,-4,-14,0,5,4,-18,0,4,9,-13,4,0,14,-5,9,-13)
$$
on the type-two rows and $(0,9,9,9,0,-18,9,-9,9)$ on the type-three rows. Each certificate is obtained by rational elimination and checked by multiplying back in all 56 slots. Since $V$ has second coordinate 2, the denominator of $b-V/36$ is exactly 18 in the ambient lattice as well.

Consequently, with brackets now denoting classes modulo $Q_4$ and extending scalars to $K$ where needed,
$$
 \boxed{[b]=[p(a_i)]=-[p(\rho)]=[V]/36
            =(\gamma/108)[p(c_O)] .}
$$
This also agrees with [TBI's witness comparison](https://github.com/theblobinc/Witness-State-Theory/blob/8899a7b6276097d487eda85be5a8a9641e87622b/labs/wst-hodge-lab/docs/FERMAT-114-WITNESS-MATCH-20261231.md), $[p(c_O)]=36\gamma[p(\rho)]$. The statement is in signed profiles. Enlarging the integral relations to include the two prime-19 profiles $A,B$ changes the quotient to $\mathbf Z/2$, since their respective coordinates on $b$ are 4 and 2. Over $\mathbf Q$ that enlarged quotient vanishes. This distinction matters when comparing conventions for standard generators.

## 3. Exact vector obstruction and the marked join

For the signed permutation action $T_u e_j=e_{uj}$ use the projector $P=\frac1{36}\sum_u\chi(u)T_u$. Then
$$
 P p(v\beta)=\chi(v)V_\beta/36,\qquad P V=V .
$$
Thus the $K$-span of all $p(v\beta)$ projects into $K(A+B)$, whereas $V$ spans $K(4A+B)$. The lines differ because $A,B$ are independent. This proves the full vector obstruction, including arbitrary coefficients, conjugates and slot permutations. It concerns profiles supported only on the join packet, without auxiliary corrections.

Nevertheless, **the same marking on the two packets gives equality in the quotient without a scalar**. For the ten-letter marked profile one gets
$$
 -\gamma V_\beta-(-\gamma V)=2\gamma(A-2B)\in Q_4\otimes K ,
$$
with the last column of the certificate giving the correction exactly.

## 4. Nonzero rational Betti data can have zero profile

Fix a Pham marking on the packet of a word $w$, with one nonzero projected generator per character as in the [period audit](../../audit/period/AUDIT.md). For the ten-letter word this uses the analogous Pham generator in dimension eight. The rational packet is parametrized by $r\in K$ with character coordinates $\sigma_u(r)$ relative to these generators, where $\sigma_u(\zeta_d)=\zeta_d^u$. Indeed the projected generators are permuted by coefficient conjugation, and the first letter 1 makes the orbit free. The corresponding signed profile is
$$
 F_w(r)=\sum_{u\in U}\sigma_u(r)p(uw).
$$
It is coefficientwise purely imaginary since opposite words fold with opposite signs. In particular the real nonzero vector $b$ is an individual character label, not itself the image of a rational Betti vector by this rule. All $r\in K^+$ give zero.

There is further loss for the join. The matrices with columns $p(uw)$ have ranks 18 for each $a_i$ and **16** for $\beta$. These also give the rational ranks of $F_w$. In fact on a rational basis of $K$ the input embedding matrix is invertible over $K$, and the outputs satisfy $\sigma_v F_w(r)=T_{v^{-1}} F_w(r)$. Hence any rationally independent set of outputs remains independent over $K$. Otherwise take a shortest relation over $K$, normalize one coefficient to 1, conjugate and undo the common permutation. Subtraction forces all coefficients to be rational, a contradiction.

An explicit extra kernel is available. Let $D=\langle 2^3\rangle\subset(\mathbf Z/19)^\times$ and $\xi=\zeta_d^6$. Define $\eta_j=\sum_{h\in 2^j D}\xi^h$ for $j=0,1,2$. These are real since $-1\in D$ and rationally independent by the cyclotomic polynomial of order 19. For each $j$ the finite sum
$$
 \sum_{u\bmod 19\in 2^j D,\ u\in U}\chi(u)p(u\beta)=2A+2B
$$
is identical. Since $\sigma_u$ cyclically shifts the $\eta_j$ according to this coset and $\sigma_u(\gamma)=\chi(u)\gamma$, both $\gamma(\eta_0-\eta_1)$ and $\gamma(\eta_1-\eta_2)$ have zero join profile. They are independent and purely imaginary. Together with $K^+$ they account for all 20 kernel dimensions.

Thus nonvanishing of a Betti projection by itself does not specify its profile. If the coefficient $r\ne0$ is known, the first rotation acts by $\zeta_d$ on that coordinate. A rational polynomial taking the value $-\gamma/r$ at $\zeta_d$ would normalize it to the marked join profile. This requires coefficient readback or an independent normalization argument. No geometric cycle, period of a new cycle, or equality of Betti classes across dimensions is supplied here.

## Replay

Run `python3 -IB profile_witness.py` in this directory. It requires only the Python standard library. The [verifier](profile_witness.py) recomputes the ranks, minors, pair tests, twists, coset sums and all six certificates, comparing the CSV byte for byte. Add `--csv` to emit that CSV alone. The computation uses the defining words and marking, without an imported TBI row basis.
