# The two join incidences and their collapsed endpoints

This is a classical support argument for the short transfer to $a_2$. It uses the [first marked cylinder](../centres/CYLINDER.md), the [second line cylinder](../pencil/cylinder/CYLINDER.md), the [join computation](../audit/transfer/AUDIT.md), and [TBI's third slot identity with the auxiliary coefficient check](../surface/lead/TRANSFER.md). The nonvanishing assertion assumes those geometric comparisons. The endpoint and localization arguments below use only the indicated incidence equations and the good open on the first curve. No theta divisor or normalized inverse to a cylinder is required.

The [intersection calculation](README.md) uses the **unprojected version** in §1 throughout. The intermediate projector below is optional. For the support property of the refined diagonal intersection see Fulton, *Intersection Theory*, §§6.1 and 8.1.

## 1. Correspondences before imposing a support condition

Write $X^k$ for the degree-$d=114$ Fermat hypersurface of dimension $k$, $X=X^4$, $M=X^{12}$ and $S=C_1\times C_2$. Here $C_1$ is the normalized marked coefficient curve called $C_0$ in the first cylinder proof and $C_2$ is the normalized line curve. On $C_i\times X^3$ take the integral cylinder cycles $\Xi_i$ given by closure of the full inverse images over the coordinate tori, with their prescribed generic multiplicities. They have dimension two. Use the following labels as coordinate **names** on the fourteen-slot host $M$. Every label occurs once.
$$
\begin{array}{c|l}
 \text{forward blocks}&\text{ordered labels}\\ \hline
 A&(1,25,43,57,102)\\
 B&(39,63,68,80,92)\\
 P&(11,103)\\
 Q&(13,101)
\end{array}
\qquad
\begin{array}{c|l}
 \text{reverse blocks}&\text{ordered labels}\\ \hline
 X&(1,13,43,80,102,103)\\
 L&(25,63,101,39)\\
 N&(11,68,92,57).
\end{array}
$$
The last two words are $B_3(25)$ and $B_2(11)$ modulo 114. Let $w$ be the forward concatenation. The alternative block order is implemented by placing every coordinate in its named slot.

On each point block use one Fermat point, for instance $[\exp(\pi i/d):1]$. On $L,N$ use the fundamental curves of [AUXILIARIES §1](../AUXILIARIES.md#1-two-complete-intersections) of types three and two respectively. Auxiliary coordinates in these equations are read in the displayed orders. No character coefficient is divided out.

* Form $F\in\mathrm{CH}_7(S\times M)$ by joining the two cylinder values and the two points. More precisely, on the product of the two cylinder surfaces and the two points take the projective bundle of lines in the sum of the four tautological lines in their separate coordinate blocks. Retain the two parameters in $S$, and map the line in the sum to $M$. Push the fundamental cycle forward. The added fibre is $\mathbf P^3$.
* Form $R\in\mathrm{CH}_8(X\times M)$ by joining a variable point of $X$ and the two auxiliary curves, retaining that point of $X$. Here the bundle has fibre $\mathbf P^2$ over a base of dimension $4+1+1$.

These simultaneous joins implement the iterated binary joins, including for cycle classes on a product that are not external products. Over the original factors, any parenthesization gives a tower of projective line bundles mapping to the projective bundle of the full sum. Each intermediate tautological line includes in the sum of its leaf lines. The tower is proper and maps birationally on each component, since a final line with every block nonzero determines every intermediate line by projection. Thus the fundamental cycle pushes forward with multiplicity one. The projection formula gives the same operation with input classes, and flat base change for the projective bundles implements composition before pushing to the hosts. This argument deals with the endpoints of the binary joins without assuming all intermediate block scales are nonzero.

Let $\mathcal P$ be the sum of the idempotents for the simultaneous unit translates of $w$ on $M$, multiplied by $d^{13}$ to clear the diagonal group denominator. It is an integral combination of graphs of coordinate rotations. Indeed the coefficients after clearing are sums of all unit conjugates of roots of unity. The orbit is closed under inversion, so $\mathcal P$ is self-transpose. Define
$$
 \Gamma_0=R^t\circ\mathcal P\circ F\in\mathrm{CH}_3(S\times X).
$$
The dimension is $7+8-12=3$ and the shift in cohomological degree is $+2$. The incidence comparisons needed below are on cohomology. There is no assertion that the correspondences split Chow motives.

Let $P_S=\pi_1^1\boxtimes\pi_2^1$ with $\pi_i^1=\Delta_{C_i}-[o_i\times C_i]-[C_i\times o_i]$ at any fixed point $o_i$. This is an integral correspondence acting on $H^2(S)$ as projection to $H^1(C_1)\otimes H^1(C_2)$. On that mixed summand $\Gamma_0$ maps onto the rational $a_2$ packet on $X$.

To check this last assertion, extend coefficients to $\mathbf Q(\zeta_{114})$. Use the convention of pushforward characters, or invert all words for pullback. In each cylinder, the desired threefold lines at every unit translate are in the image of $H^1(C_i)$ by the two cylinder comparisons. Choose inverse images of a pair of these lines with the same unit label. The projected point classes are nonzero on every nontrivial point character. The join maps their tensor with the two threefold lines nontrivially to the specified translate of $w$, by equivariance and $\Phi^t\Phi=-d$ on a primitive pair. The projector discards all other terms. Similarly the projection of $R$ on each corresponding target character is nonzero, since the two projected auxiliary curves pair with their opposites by $-38$ and $-57$. Only their indicated components can contribute to that line, by rotating the separate coordinate blocks. The transposed map is therefore nonzero on each needed line by duality with the opposite line. Its output lies in the indicated fourfold line by equivariance under rotations of the six target slots. This proves surjectivity after scalar extension, and hence over $\mathbf Q$. No separate algebraicity of an odd-degree input is used.

**Unprojected version.** For surjectivity *after projection at the output*, one may omit $\mathcal P$ altogether and take $\Gamma_0=R^t\circ F$. Here is the check, which also avoids the large clearing factor. Feed $F$ a mixed tensor mapping to the threefold lines $uA,uB$. Within the output packet, the coordinate labelled $1$ forces the target translate to be $u a_2$. Slots $103$ and $13$ then force exactly the $u$ translates of the two point characters, since the other slot of either pair is its negative. Formally these constraints follow by rotating the surviving slots separately, as $R^t$ intertwines those rotations. Rotations of the four coordinates of either auxiliary block then select precisely the opposite projections of the two raw auxiliary curves in the contraction. Thus there is just one matching Fourier component, the same nonzero one as above, without the clearing factor. This proves that the output projection of the unprojected map surjects onto the desired packet. In particular its transpose followed by $P_S$ is injective on that packet, by the perfect pairing on the packet. This argument by itself makes no assertion about other output components on arbitrary inputs. The [two-sided calculation](README.md#2-the-scalar-and-the-sign) controls the particular adjoint composition. All support statements below hold with either choice of $\Gamma_0$.

## 2. The endpoint that can defeat a raw elimination

On $M$ work with homogeneous $d$th powers $z_j^d$, writing the subscript $j$ as a slot label from the table. At any point of the incidence there is one common scale for these fourteen powers. A rotation in $\mathcal P$ has no effect on them. Denote the powers in the ordered $X$ block by $X_0,\ldots,X_5$, and the other powers by $Y,Z,U,V,W,R_4$ so that
$$
 A=(X_0,Y,X_2,Z,X_4),\qquad
 B=(U,V,W,X_3,R_4).
$$
Here $R_4$ denotes the last power in the second block and $R$ denotes the correspondence. Since the appended blocks are Fermat pairs they are
$$
 P=(-X_5,X_5),\qquad Q=(X_1,-X_1).
$$
The last two reverse blocks thus have powers $(Y,V,-X_1,U)$ and $(-X_5,W,R_4,Z)$. Their Fermat sums and the second defining equations of the auxiliary curves imply
$$
 X_1=Y+U+V,\qquad X_5=Z+W+R_4,\qquad
 U^3=27YVX_1,\qquad R_4^2=-4WX_5. \tag{1}
$$
For type three raise the equation $z_{39}^3=C z_{25}z_{63}z_{101}$ to power 38 and then cube, using $C^{38}=-3$. For type two raise $z_{92}^2=Cz_{11}z_{68}$ to power 57 and square, using $C^{57}=2$. All implications are homogeneous and remain true when a whole block vanishes. They are necessary conditions. No converse about choices of roots is required.

A point of the **parameter** $X$ in $R$ can belong to the torus even when the scalar multiplying its tautological line is zero. In that case every $X_i$ in $M$ is zero, and both point blocks vanish. Equations (1) and the Fermat sum on $A$ force
$$
 U=R_4=0,\qquad Z=V=-Y,\qquad W=Y.
$$
Here $Y\ne0$ since otherwise the fourteen powers are all zero. In particular the first cylinder value in power coordinates would have to be
$$
                     [0:1:0:-1:0]. \tag{2}
$$
This is the only possible collapsed target configuration in power coordinates. It is not enough simply to assume that the target parameter has all coordinates nonzero.

Take the nonempty open $C_1^\circ$ from [the boundary check on the first cylinder](../centres/CYLINDER.md#1-a-complete-rational-curve-in-a-smooth-open). The whole parameter line there has base-point-free power coordinates
$$
 [A_f^3 C_f:A_f B_f C_f^5:A_f^2 B_f^5:Q_f^2:B_f C_f g^{19}],
$$
where $A_f,B_f,C_f,Q_f$ are the homogeneous coefficient polynomials and $g$ is the homogenizing variable. The power image of $\Xi_1$ over this open lies in this family also on the coordinate boundary. Indeed the family with its parameter retained is proper over $C_1^\circ$, its image in $C_1^\circ\times\mathbf P^4$ is closed, and it contains the power image on the dense defining locus. The second power being nonzero forces both the first and third powers nonzero. Thus (2) is impossible there. This includes the point at infinity on every good parameter line and requires no assumption about the leading coefficient of $C_f$.

It follows that over $C_1^\circ$ and the target torus the six powers in $M$ really are a common **nonzero** multiple of the six target powers. The $A$ and $B$ scales are nonzero by slots $1,43,102$ and $80$ respectively. Both point scales are nonzero by $103,13$. The $L,N$ scales are nonzero by $101,11$. In particular no intermediate scaling in any binary parenthesization can lose a further constraint. Hidden coordinates may still vanish, so (1) must be used without inverting a hidden coordinate unless that case has been treated.

## 3. Localization preserves the mixed action

Let $H\subseteq X$ be a closed algebraic subset containing the target coordinate boundary and the closure of the torus projection defined by (1) with $A,B$ on the two closed swept power surfaces. Only containment is needed. If $H$ is proper, the following proves that the mixed witness is carried on it.

Each graph term of $\Gamma_0$ is represented by a cycle supported on the projection of the matching incidence in $S\times M\times X$. Indeed composition pulls back the two supports by flat projections, intersects by the refined diagonal in the smooth host, and pushes forward properly. The refined class is a cycle class on the intersection itself even in excess dimension. Equivalently one can intersect the two projective-bundle sources over the diagonal of $M$ and then push forward. The argument does not replace a refined product by the fundamental cycle of a possibly excessive set.

Put $T=C_1\setminus C_1^\circ$, a finite set. By §2 the support just described is contained in
$$
              (S\times H)\ \cup\ (T\times C_2\times X).
$$
Retain a cycle representative $\Gamma_H$ supported on $S\times H$, discarding components supported over $T$. Equivalently restrict over $C_1^\circ$, lift the supported cycle there by closure, and use Chow localization for the difference. The difference is a sum of pushforwards from $\{t\}\times C_2\times X$ with $t\in T$. It acts as zero on $H^1(C_1)\otimes H^1(C_2)$ by the projection formula, since every class in that summand restricts to zero at a point of the first factor. In particular
$$
             \Gamma_H P_S=\Gamma_0 P_S
             \quad\text{as cohomological actions}.
$$
One should not assert this equality in the Chow group. Precomposition by a degree-one projector can leave a homologically trivial point difference.

The composition $\Gamma_H\circ P_S$ itself has a representative supported in $S\times H$ by the same support property of refined products. Its action on integral degree-two classes of $S$, followed by Poincaré duality on $X$, lands in the image of $H_4(H,\mathbf Z)\to H_4(X,\mathbf Z)$. Explicitly, cap the fundamental cycles of the supported correspondence with the pullback of the input and push to $H$. Thus the mixed action is realized by a properly supported topological cycle, with no need to represent the mixed input on $S$ by equations for a divisor.
