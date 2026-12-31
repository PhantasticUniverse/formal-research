# Signed periods and the linear surface test at degree 114

The [table](periods.csv) gives the normalized periods of three marked classes on their respective diagonal twists. All 108 values belong to the **real cyclotomic field**. For each twist, the row with unit 1 has value 1. Together the rows give a signed linear functional on arbitrary surface classes, including classes with components outside the chosen packet. The calculation uses no algebraicity hypothesis. A separate plane calculation below checks the signs directly at degree 114. These planes have zero exceptional projection.

## 1. Marking and an independent tube calculation

Put $d=114$, $N=d^5$, $\epsilon=e^{\pi i/d}$, $\zeta=\epsilon^2$, $K=\mathbf Q(\zeta)$, $K^+=K\cap\mathbf R$ and $U=(\mathbf Z/d)^\times$. On $X=\{F=\sum_{j=0}^5 x_j^d=0\}\subset\mathbf P^5$ use coordinate rotations $g_j$ by $\zeta$ acting by pushforward. For $b$ with entries in $1,\dots,d-1$ summing to $3d$, let $E_b$ be the character projector with eigenvalues $\zeta^{b_j}$. Use the three representatives, indexed from zero,

$$
a=(1,7,78,79,86,91),\quad(1,13,43,72,103,110),\quad(1,13,43,80,102,103).
$$

Each packet $O$ consists of $b=[ua]_d$, with $u\in U$ represented in $1,\ldots,d-1$. Every such $b$ has sum $3d$. Let $P=\sum_{b\in O} E_b$. Take the simplex $\Delta=[\epsilon:y_1:\cdots:y_5]$, $y_j\ge0$, $\sum y_j^d=1$, oriented by $dy_1\cdots dy_4$. Write

$$
\delta=\prod_{j=1}^5(1-g_j)\Delta,\qquad c=(g_0^{76}-g_0^{38})P\delta.
$$

The character-line and intersection inputs from [Pham's presentation in Looijenga, §2](https://arxiv.org/pdf/1005.1733#page=4) are multiplicity one in primitive homology and $(E_b\delta,E_{-b}\delta)=w_b/N$, where $w_b=\prod_j(1-\zeta^{b_j})$. The latter normalization also receives a geometric sign check in §4.

Take the Euler contraction $\Omega=\iota_{\sum x_j\partial_{x_j}}(dx_0\wedge\cdots\wedge dx_5)$ and $R_b=\mathrm{Res}(x^{b-\mathbf1}\Omega/F^3)$. Residues use the positive normal circle first and divide the tube integral by $2\pi i$. Put $\alpha_j=b_j/d$, $s_j=2\sin(\pi j/d)$, and $H_b=\prod_j\Gamma(\alpha_j)/(2\pi)^3$. Then $w_b=\prod_j s_{b_j}>0$ since $\sum b_j=3d$.

Vary **only the zeroth coordinate** on the tube by $x_0=\epsilon(1-\tau)^{1/d}$, with branch 1 at $\tau=0$. Then $F=\tau$. The $x_0\,dy_1\cdots dy_5$ term vanishes and the other terms give $-dx_0\wedge\iota_y(dy_1\wedge\cdots\wedge dy_5)$. The contraction on the simplex is $dy_1\cdots dy_4/y_5^{d-1}$. Its weighted integral with $\prod y_j^{b_j-1}$ is $d^{-4}\prod_{j>0}\Gamma(\alpha_j)/\Gamma(3-\alpha_0)$ by substituting $y_j^d$. The normal factor, including the monomial, is

$$
\frac{\epsilon^{b_0}}{d}(1-\tau)^{\alpha_0-1}\frac{d\tau}{\tau^3}.
$$

Its residue contributes $(1-\alpha_0)(2-\alpha_0)/2$ times $\epsilon^{b_0}/d$. The two minus signs from the contraction and $dx_0$ have cancelled. Applying reflection to $1/\Gamma(1-\alpha_0)$ and multiplying the five rotation factors gives

$$
B_b=(2\pi i)^{-2}\int_\delta R_b=-\frac{i w_b H_b}{2N}.
$$

Write $\gamma=\zeta^{38}-\zeta^{76}=i\sqrt3$, $\sigma_u(\zeta)=\zeta^u$, and $\chi(u)=1$ or $-1$ according as $u=1$ or $-1$ modulo 3. The coefficient of $E_b\delta$ in $c$ is $-\sigma_u\gamma=-\chi(u)\gamma$. Hence the normalized period at $a$ is $t=-\sqrt3\,w_a H_a/(2N)<0$.

## 2. Simultaneous reduction on the diagonal twist

Let $\kappa=t^d$ and $Y=\{\kappa x_0^d+\sum_{j>0}x_j^d=0\}$. Transport by $\phi:Y\to X$ multiplying $x_0$ by $t$. Use the displayed equation for $R'_b$ on $Y$. Set $c'=\phi_*^{-1}c$ and $q_b(v)=(2\pi i)^{-2}\int_v R'_b$. Since $\phi^*R_b=t^u R'_b$, the full answer is

$$
\boxed{Q_b=q_b(c')=\chi(u)\frac{\sqrt3\,w_b H_b}{2N |t|^u}.}
$$

The sign uses odd $u$. Dropping the determinant in $\phi^*\Omega$ would give the wrong power. For a rational homology class $v$ one has $Pv=c'$ exactly when $q_a(v)=1$. Indeed the ratios of periods to those of $\phi_*^{-1}\delta$ are coefficients in a rationally marked character basis. They transform by $\sigma_u$, since applying it to the projector changes $E_a$ to $E_b$. This assertion concerns the ratios. In particular $q_b(v)=Q_b\sigma_u(q_a(v))$ and $q_a(v)\in K$.

Here is a derivation of the table independent of the supplied radical and twist files. Use 113 variables $L_j=\log(\Gamma(j/d)/\sqrt{2\pi})$ and 57 variables $S_j=\log s_j$, folding $S_{d-j}=S_j$. Replace $\log 2,\log 3,\log 19$ by $S_{57},2S_{38},2\sum_{k=1}^9 S_{6k}$, respectively, using the cyclotomic norm product for 19. Impose

$$
L_j+L_{d-j}=-S_j,\quad
\sum_{k=0}^{p-1}L_{j+kd/p}=L_{pj}+(1/2-pj/d)\log p,\quad
\sum_{k=0}^{p-1}S_{j+kd/p}=S_{pj}
$$

for reflection and, in the sums, $p=2,3,19$ and $0<pj<d$. The first two are [reflection and Gauss multiplication](https://dlmf.nist.gov/5.5). The last follows by taking absolute values in the factorization of $1-\zeta^{pj}$. These are genuine identities of real logarithms.

The simultaneous rational row reduction has rank 132. Put $S_2,S_4,\ldots,S_{38},S_{57}$ last. These twenty columns and eighteen Gamma columns remain free. For

$$
A_b=S_{38}+\sum_j(S_{b_j}+L_{b_j})-\log(2N)
$$

the [verifier](verify.py) checks that $d A_a=\log\kappa$ and $A_b-u A_a=\log|Q_b|$ have zero free Gamma coefficients, integral sine coefficients, and **even** total over the first nineteen sine columns. Thus $\kappa,Q_b\in K^+$ because $s_{2j}=i\zeta^{-j}(1-\zeta^{2j})$ and $s_{57}=2$. No independence of logarithms is presumed.

Multiply the factors in [periods.csv](periods.csv) raised to the indicated signed integer powers, then multiply by the sign column. The last column lists the signs under the 18 embeddings $\sigma_v$ for increasing $v\in U$, $v<57$. Indeed each sine transforms by the sign $(-1)^{(v-1)/2+\lfloor vj/d\rfloor}$ times $s_{[vj]_d}$ using the lift $\epsilon\mapsto\epsilon^v$. The verifier checks composition with the generator 5 modulo sign on all these monomials. The signatures concern field conjugates of each fixed number, distinct from moving between rows of the table.

**Period fields within a packet coincide.** Since $B_b=-Q_b t^u/(\sigma_u\gamma)$ and $t^d\in K^+$, Bézout gives $K(B_b)=K(t)=K(B_a)$ for all $u$. This argument gives no identification between different packets.

## 3. A signed linear pairing

Reflection gives $H_b H_{-b}=1/w_b$. Thus each complementary pair satisfies the checked identity

$$
Q_b Q_{-b}=-\frac{3w_b}{4N^2\kappa}.
$$

For arbitrary $v\in H_4(Y,\mathbf Q)$ its coefficient on the $b$ line relative to $\phi_*^{-1}E_b\delta$ is $-\sigma_u\gamma\,q_b(v)/Q_b$. The coefficient for $c'$ on the opposite line is $+\sigma_u\gamma$. Consequently

$$
\boxed{c'\cdot v=\frac3N\sum_{b\in O}\frac{w_b q_b(v)}{Q_b}
=-4N\kappa\sum_{b\in O} Q_{-b}q_b(v).}
$$

In particular $(2\pi i)^2\mathrm{PD}(c')=-4N\kappa\sum_b Q_{-b}R'_b$ under the integration comparison. With $v=c'$ the trace of $w_a$ is 152, giving $456/N=1/42224004$. The separate marked profile functional with weights $2\chi(u)$ evaluates to $-72\gamma$ on the Betti ratios. Multiplying that functional by $\gamma$ gives 216.

For a complete intersection with $F_Y=\sum_{j=1}^3 f_j g_j$, write $C_b$ for the coefficient of $x^{d\mathbf1-b-\mathbf1}$ in the Jacobian determinant of $(f_1,g_1,f_2,g_2,f_3,g_3)$. Under the hypotheses of [Villaflor Loyola, Theorem 1.2](https://arxiv.org/pdf/1812.03964#page=2), $q_b=C_b/(2\kappa d^6)$, so the pairing becomes $-2\sum_b Q_{-b} C_b/d$. One nonzero value detects a nonzero projection. A zero value alone is inconclusive. For $q_a(v)\in K^+$, the eighteen signed pairings $c'\cdot g_0^k v$ for $0\le k<18$ recover $q_a(v)$ linearly. They equal $3\mathrm{Tr}_{K/\mathbf Q}(w_a\zeta^k q_a(v))/N$, and the relative traces $\zeta^k+\zeta^{-k}$ form a basis by their degrees in $\zeta+\zeta^{-1}$. More generally the first 36 pairings suffice for arbitrary rational $v$ since $1,\zeta,\ldots,\zeta^{35}$ form a basis of $K$ and its trace pairing is perfect. Both tests require access to the target pairing or periods.

## 4. Direct degree-114 plane calibration

Write $x_{2j}=z_j$, $x_{2j+1}=v_j$ for $j=0,1,2$ and take the plane $L_k$ given by $z_j=\lambda_j v_j$, $\lambda_j=\epsilon\zeta^{k_j}$. Only words with consecutive pairs $(e_j,d-e_j)$ can contribute, by simultaneous rotation of each pair. Put $S=\sum |v_j|^{2d}$. A tube in the chart $v_0=1$ is

$$
z_j=\lambda_j v_j(1-\tau\bar v_j^d/S)^{1/d}.
$$

It has $F=\tau$ and glues using the transition for a degree-$d$ normal coordinate, taking a small constant $|\tau|/\sqrt S$. The omitted base hyperplane has measure zero. In $\Omega=-dz_0\wedge dz_1\wedge dv_1\wedge dz_2\wedge dv_2$ the leading normal term has three negative derivatives. The determinant of the derivatives of $\tau(1,\bar v_1^d,\bar v_2^d)/S$ with respect to $(\tau,\bar v_1,\bar v_2)$, modulo $dv_1,dv_2$, is $\tau^2 d^2(\bar v_1\bar v_2)^{d-1}/S^3$. This follows by subtracting multiples of the first column. The residue picks just this order. Since $d\bar v\wedge dv=2i\,d\Re v\wedge d\Im v$, the normalized period is

$$
\frac{\prod_j\lambda_j^{e_j}}{d\pi^2}
\int_{\mathbf C^2}\frac{|v_1v_2|^{2d-2}}{S^3}\,dV
=\frac{\prod_j\lambda_j^{e_j}}{2d^3}.
$$

The substitution $v_j\mapsto v_j^d$ contributes $1/d^2$ counting sheets. Each block of the complete intersection determinant with $f=z-\lambda v$, $g=(z^d+v^d)/f$ is $g_v+\lambda g_z$. The required coefficient is $d\lambda^e$, agreeing in sign and magnitude with the period. On $Y$ replace $z_0$ by $t z_0$ in the two polynomials of the first block. The chain rule multiplies the determinant by $t$ and substitution multiplies its chosen coefficient by $t^{d-e_0-1}$. After division by $\kappa=t^d$ this gives $t^{-e_0}$, precisely the factor from the transported tube. Thus the test checks the twist exponent as well as the absolute sign.

There is a separate **oriented intersection check**. Dividing by $B_b$ gives the plane coefficient $-d^2\prod_j\zeta^{(k_j+1)e_j}/(1-\zeta^{e_j})$. Multiplying by $w_b/N$ and summing over the three independent $e_j$ gives

$$
\delta\cdot L_k=\prod_j(\mathbf1_{k_j=0}-\mathbf1_{k_j=-1})
$$

with indices modulo $d$. Indeed each Fourier sum is $d(\mathbf1_{k=-1}-\mathbf1_{k=0})$. Geometrically the only possible intersection is the first vertex. The $y_1$ ray contributes the first factor. Near it $dy_1\cdots dy_4$ induces positive orientation in $y_2,\ldots,y_5$ by the simplex equation. Each remaining pair gives the local degree of $(p,q)\mapsto p-\lambda q$ on $C\times C$ with $C=[0,\infty)-\zeta[0,\infty)$. The degree is $\mathbf1_{k=-1}-\mathbf1_{k=0}$, giving two cancelling sign reversals. The verifier counts sectors for all 114 phases and every half-integral test direction in units $\pi/d$. For rays $2i$ and $d+2k+1+2j$, $i,j\in\{0,1\}$, the contribution on the shorter intervening arc is its orientation times $(-1)^{i+j}$. These directions cover all chambers. This tests both the absolute simplex sign and the use of forward rotations.

One more check compares two such planes. Let $m$ be the number of coincident phases. Summing the product of opposite plane coefficients times $w_b/N$ gives $(d-1)^m(-1)^{3-m}/d$, as each single Fourier sum equals $d-1$ for a match and $-1$ otherwise. The degree-one ambient components add $1/d$. The result agrees with the direct geometric intersection
$$
L_k\cdot L_l=\frac{1-(1-d)^m}{d}.
$$
Indeed the planes are disjoint for $m=0$ and otherwise meet cleanly along $\mathbf P^{m-1}$. The excess bundle has Chern polynomial $(1+H)^m/(1+dH)$ by dividing the normal class of one plane in $X$ by that of the common locus in the other plane. Taking the coefficient of $H^{m-1}$ gives the formula.

## Reproduction

Run with Python 3.12 and SymPy 1.13.2 from this directory.

~~~sh
export PYTHONDONTWRITEBYTECODE=1
python3 -IB verify.py
python3 -IB verify.py --csv | cmp - periods.csv
python3 -IB verify.py --release ../..
~~~

Only the last command requires the earlier release. It compares every previous radical and twist in the simultaneous logarithm quotient. All 108 radicals and all three twists agree exactly. The first two commands stand alone. The computer checks finite algebra and local degree counts. The tube argument, character presentation and general complete intersection formula are mathematical inputs. No exceptional surface equation or measurement on such a surface is supplied here.
