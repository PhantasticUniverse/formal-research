# All four axis channels pass the determinant test and fail the primitive test

The [single-axis example](NONSPLIT.md) left a question about its presentation. We change the slopes, open all four axes on each side and replace the filtered line bundles by quotients and kernels. At the split sum of the new four corners the full equation
$$
                     e^2+\mathrm{ob}_\xi=0
$$
still forces the mixed period to be zero. This holds for **arbitrary** arrows, including loops and opposite pairs. The determinant equations themselves are simultaneously solvable in all eight mixed directions.

The key is an obstruction on the **image of compositions**. It also applies to other presentations satisfying the trace condition below. It does not exclude all connected product constructions, or arbitrary deformations after first gluing at the central period.

## A criterion independent of the number of arrows

Use the [connected conventions](CONNECTED.md). For different vertices $i,j$ on the first fourfold consider the map
$$
 (f,\alpha)\ \longmapsto\
 \mathrm{tr}\!\left(\exp(T_i)\alpha f\right),\qquad
 f:A_i\to A_j,\quad \alpha:A_j\to A_i[1].
$$
Use the same definition on the other side. Suppose on one side all these traces have **only degree one**, including the reverse orientations. Then no mixed quadratic solution exists for the following characters, with $k=i$ on $X$ and $k=\tau-i$ on $Y$,
$$
 \mathrm{ch}(A_i)=r+a_i\theta_X+W_i^X,\qquad
 \mathrm{ch}(B_i)=r+b_i\theta_Y+W_{\tau-i}^Y.
$$

Indeed take the diagonal equation on a single corner and trace against its first-factor Atiyah class. In the mixed component a two-step path uses a degree-zero map and a reverse degree-one class on each side. Its first-factor trace is zero by the hypothesis. The two orders of loop terms cancel by graded cyclicity and naturality across the degree-zero map. The obstruction contributes
$$
             r\,\delta W_i^X-a_i b_i\theta_X D,\qquad
             D=\delta\theta_X=-\delta\theta_Y .
$$
The contraction of $W_i^X$ has no monomial in which the holomorphic index also occurs antiholomorphically, while every polar monomial has such a repeat. The primitive projection has rank eight in the mixed entries. The second side gives the same argument with roles exchanged. Thus even the diagonal equations are impossible, irrespective of the pure and off-diagonal blocks.

There is a useful sufficient condition for the trace hypothesis. If a composition reduces by cyclicity and naturality to a sum of traces between lines of distinct first divisors $d,d'$, the scalar return $h$ satisfies $(d'-d)h=0$. Differences of rank at least two force $h=0$. For rank one the return lies on the antiholomorphic row line. If in this case $dh=0$ as well, $\exp(d)h=h$. This last property holds when both divisors are multiples of the same axis. A general rank-one difference with a common background divisor need not have the property. Non-scalar curvature alone does not ensure a nonzero primitive return.

## Rank and character

Use $r=283$, $a=(30,18,30,18)$ and $b=(-72,120,-72,120)$. This triples the four proposed coefficients while keeping unit Weil coefficients. The [strict curvature checks](STRICT.md) include the original rank 16. Here each square is at least $324>283$. The sum of the external products has character
$$
 320356+27168\Theta+2\,\mathrm{Re}(i^\tau\Omega_X\Omega_Y).
$$
The polar part has changed with rank. The primitive part has the requested normalization. We make no stability assumption on arrows.

On each side call the higher coefficient $+$ and the lower $-$. A high factor is $F_+=U_+/K$ with a subline $K$ of class $-N\theta$. A low factor is $F_-=\ker(U_-\to M)$ with a quotient line $M$ of class $N\theta$. Take $N=2048$. Specify both as quotients first, dualizing for the low ones. For a desired coefficient $c$ use $c'=c$ for a high quotient and $c'=-c$ for the quotient to be dualized. Its source is the following sum of 284 lines.

* Take the [sixteen phase lines](GLUING.md) of the required phase, and four axis lines with classes $c'D_l$.
* Take eight copies of one flat line.
* Add the 256 lines in this table. Entries are in units of $N/2$ on the four axes.

| Vector | Multiplicity |
|---|---|
| $(-1,-1,-1,-1)$ | 16 |
| Three entries $1$, the other $0$ | 8 for each missing axis |
| One entry $-1$, the others $0$ | 10 for each axis |
| One entry $1$, another $-1$ | 14 for each ordered pair |

For each nonempty subset of $s$ axes the sum of the corresponding square-free products of entries is $(-2)^s$. Thus these 256 characters sum to $255+e^{-N\theta}$. Removing the subline gives $283+c'\theta+W_k$. Duality preserves $W_k$.

Give all lines general flat twists, subject to the eight equal copies and the following matching in the **actual** $U_\pm$. For each axis tie its four distinguished axis lines by using the same twist up to independent twists from that elliptic coordinate. Thus any two distinct factors have acyclic line differences whenever the difference is degenerate, except possibly corresponding distinguished axes. For those axes equal powers still give acyclic differences. This follows by taking the twists nontrivial on the connected kernels, with only finitely many comparisons. The distinguished axis powers in the two factors differ by 12 on $X$ and 192 on $Y$. All twists of $K,M$ are independent. We can impose additional open conditions on the eight flat copies as explained below.

## Choosing the maps and lifting the reverse classes

We need local freeness, indecomposability and surjectivity of
$$
 \mathrm{Ext}^1(F_+,F_-)\longrightarrow\mathrm{Ext}^1(U_+,U_-)
$$
on every high-low pair. Write $s:K\to U_+$ and $t:U_-\to M$. The differences $U_\pm-K$ and $M-U_\pm$ are ample term by term, since every absolute eigenvalue in the sources is at most $N/2$. In the complexes $[K\to U_+]$ and $[U_-\to M]$ put both $U$ terms in degree zero. The degree-one and degree-two terms of the Hom complex have no higher cohomology. The only possible obstruction to the displayed surjection is the cokernel of
$$
 H^0(K^\vee U_-)\oplus H^0(U_+^\vee M)
 \longrightarrow H^0(K^\vee M),\qquad
 (h,g)\longmapsto t h+g s .
$$
Indeed a Čech degree-one cocycle in the middle line sums lifts first through the acyclic degree-one terms, then has only this degree-two defect.

Here is a simultaneous choice making that map onto. On the eight repeated flat entries on each side choose eight product sections. On coordinate zero they have one common section of degree $N$ per side. On each other coordinate take a basepoint-free pencil of degree $N$ and use all eight tensor choices. All coordinate-zero divisors are reduced and pairwise disjoint between vertices. This is possible by global generation. Write $P_h,P_l$ for the two repeated flat lines in the actual sources.

* On a last coordinate, multiplication by the pencil in $K^\vee P_h$ on sections of $P_h^\vee M$ is an isomorphism onto the degree-$2N$ space, with the two pencil components as inputs. The pencil sequence has kernel after twisting of degree zero and nontrivial by the general flat choice, so both its cohomologies vanish. The same works for the pencil in $P_l^\vee M$ on the other side.
* On coordinate zero, the two images of dimension $N$ have zero intersection. A common section would be divisible by the two disjoint divisors and leave a section of $P_h^\vee P_l$ on that coordinate, which is nontrivial of degree zero. Together they span.

Künneth proves the claimed surjectivity. The argument uses both sides together.

For clarity we give details ensuring **indecomposability** without assuming simplicity. Work on each quotient before duality. Choose a point for every source line where only its component of the subline map is nonzero. For the eight repeated copies use the eight combinations of zeros of the opposite pencil entries, off the first-coordinate divisor. For the other 276 points take distinct first coordinates on that divisor. Prescribe the remaining sections at these 284 points. They interpolate there and at one more arbitrary point. Indeed one can spend one translated $2\theta$ per unwanted point to vanish there and stay nonzero at the desired point, using degree-two lines on the coordinate curves. The remaining line is globally generated, since even after this subtraction its class minus $\theta$ is ample. A product of two ample lines on an abelian variety is generated by twisting the factors oppositely to avoid zeros. Away from the prescribed points simultaneous vanishing of the 276 remaining components thus has codimension 276 in the section parameters at each point. The incidence bound gives a nowhere-zero tuple. The same choice works independently at all vertices.

Any endomorphism lifts uniquely to the source preserving the subline by $\mathrm{Ext}^{0,1}(U,K)=0$ for the quotient presentation. At the chosen points the diagonal entries and the entire repeated flat block must equal the subline scalar times the identity. Between distinct line types maps can only increase slope strictly, by positivity of an effective nonzero divisor. Subtracting the scalar leaves a strictly triangular endomorphism. An idempotent is therefore zero or one. The factors are nonsplit and indecomposable. They are unstable, for example a positive triple line injects into the quotient as a sheaf and has slope larger than the mean. Dualizing preserves instability.

The old positive $P$ lines are no longer isolated in this presentation. For each of the six in a quotient source, choose a triple line missing a coordinate on which $P$ has positive diagonal entry. Its difference from $P$ has full rank and index one. The [exact calculation](verify_axes.py) gives absolute determinant at least 1071644672. This contributes to $\mathrm{Ext}^1(P,F_+)$ unchanged since $\mathrm{Ext}^{1,2}(P,K)=0$. The dual assertion holds for the kernel factors. In particular, for an old product line mapping as a subbundle into a corner, the high-side group times a nonzero map on the other side gives dimension greater than eight in outgoing degree one. Modding out by the line itself can remove at most eight dimensions. The earlier isolated-subbundle argument using these lines is unavailable.

## Actual determinant returns

A map $U_-\to U_+$ between the distinguished lines on an axis descends by restriction and projection to $F_-\to F_+$. It is nonzero for a nonzero section by the vanishings below. On that elliptic curve choose a reverse degree-one class Serre-dual to the section, normalized to yield the coordinate one-form. It lifts to the actual factors by the surjectivity above. The scalar trace of the composition is unchanged by cyclicity and is zero against the other axes. This works on every edge. Thus determinant returns span all sixteen one-form tensors, including the eight desired mixed ones.

For a coordinate period, choose the corresponding axes on both sides. Each odd-to-even arrow uses the $X$ map and the reverse $Y$ class, and the return uses the reverse $X$ class and the $Y$ map. On each edge choose the scalar so the even return is $-r(a_0-b_0)D/2$. The odd return has opposite sign, and $a_1-b_1=-(a_0-b_0)$. This cancels all four determinant equations. More generally, for a matrix of coefficients use the four $X$ maps tensored with the respective linear combinations of reverse $Y$ classes, and the fixed sum pairing each reverse $X$ class with its $Y$ map. The diagonal trace pairing just proved gives the matrix. This is a test of the determinant equations only.

## Why the primitive test applies to every arrow

Write $p:U_+\to F_+$ and $j:F_-\to U_-$. For line sums we have
$\mathrm{Ext}^{0,1,2,3}(U_\pm,K)=\mathrm{Ext}^{0,1,2,3}(M,U_\pm)=\mathrm{Ext}^{0,1,2,3}(M,K)=0$
by duality and ampleness. A subscript on $p,j$ below distinguishes vertices.

1. Low to high. Every Hom is uniquely $p f j$ with $f:U_-\to U_+$ by the vanishings. A reverse extension gives $j\alpha p$. Cyclicity and naturality compute the exponential trace on the line sums.
2. High to low. The Hom gives $j f p$. Every reverse extension is $p\alpha j$ for a line-sum extension. First extend to $U_-$ using $\mathrm{Ext}^2(M,F_+)=0$, then lift across $p$ using $\mathrm{Ext}^2(U_-,K)=0$.
3. High to high at distinct vertices. Lift $f p_i$ through $p_j$. The lift vanishes on $K_i$ since $\mathrm{Hom}(K_i,K_j)=0$. Thus $f=p_j h$ with $h:F_i\to U_j$. Lift $\alpha p_j$ to $b:U_j\to U_i[1]$ using $\mathrm{Ext}^2(U_j,K_i)=0$. The trace reduces to that of $(h p_i)b$ on $U_j$.
4. Low to low follows by duality, reversing order and signs of divisors. The degree-one support property is unchanged.

Only corresponding axes can contribute to these traces. Full-rank differences kill scalar one-form returns by the wedge test. All remaining degenerate differences except the axes were killed by the flat choices. On an axis the scalar one-form wedges to zero with the source divisor. This proves the criterion even for the full groups. The proof does not use the absence of any paths of length two.

[Replay](verify_axes.py) checks the characters, the outgoing indices, the four channels, the determinant equations for a basis, and both primitive ranks. The vector-bundle, lifting and trace arguments are mathematical proofs.
