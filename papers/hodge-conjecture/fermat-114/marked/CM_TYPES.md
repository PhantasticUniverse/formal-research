# Which CM factors are covered by degree 114?

Assume the extension of the rational Hodge conjecture to all products of degree-114 Fermat hypersurfaces. Its abelian consequence applies to all products, with arbitrary multiplicities, of the **57 simple complex isogeny classes** listed in [cm_types.csv](cm_types.csv). The count uses the ordinary Fermat character decomposition and the [classification of CM abelian varieties up to isogeny](https://www.jmilne.org/math/CourseNotes/CM.pdf#page=30). It does not encompass arbitrary CM types over subfields of the cyclotomic field.

## Transfer

Let $C$ be the Fermat curve of degree $114$, of genus $6328$. Addition of $6328$ Abel images gives a surjection $C^{6328}\to J(C)$ by Riemann–Roch. Every abelian subquotient of a power of this Jacobian is isogenous to a quotient of a power by Poincaré reducibility. Thus any such abelian variety, and any product of these with the Fermat hosts, is the target of a surjective morphism from a product of Fermat hypersurfaces.

For a surjection $f:Y\to X$ between smooth connected projective varieties of relative dimension $r$, take an ample class $H$ on $Y$. The projection formula gives
$$
 f_*(H^r f^*\alpha)=c\alpha,
$$
where $c>0$ is the degree of $H^r$ on the general fibre. This transfers algebraicity with rational coefficients to the target. Any Fermat degree dividing $114$ can also be used in the target by taking the appropriate powers of coordinates.

Conversely a dominant rational map from a product of these Fermat hosts to an abelian variety extends by [Weil's extension theorem, Milne 3.2](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=23), and factors up to translation through the Albanese. Factors of dimension at least two have trivial Albanese by weak Lefschetz. For zero-dimensional factors choose a dominant component. This explains why the Jacobian list exhausts direct abelian domination by these products. The extension step here is specific to abelian targets.

## Counting the simple factors

Write $K=\mathbf Q(\zeta_{114})$, $U=\mathop{\mathrm{Gal}}\nolimits(K/\mathbf Q)$ in unit coordinates. For each ordered triple $w=(a,b,c)$ of nonzero residues summing to zero modulo $114$, form
$$
 S_w=\{u\in U:[ua]_{114}+[ub]_{114}+[uc]_{114}=114\}.
$$
Here residues lie in $1,\dots,113$. These sets give the holomorphic embeddings, lifted to $K$. Reversing all characters takes the complementary type, already a unit translate.

Indeed the rational orbit projector on the Jacobian comes from its diagonal automorphisms. On this summand the rational group algebra acts through the character field $K^{U_w}$ where $U_w$ fixes the ordered triple. The first cohomology is rank one over this field since each complex character occurs once. The CM type is consequently $S_w/U_w$. Put $H=\{u\in U:uS_w=S_w\}\supseteq U_w$. This type is induced from the primitive type $S_w/H$ on $K^H$ because any further descent would enlarge the stabilizer. By the CM classification the orbit summand is isogenous to $|H|/|U_w|$ copies of the corresponding simple variety of dimension $18/|H|$. Two primitive pairs so obtained are isomorphic exactly when the lifted sets are unit translates, because every isomorphism of subfields extends to an automorphism of $K$. Thus multiplicity is the count of ordered triples in a type orbit divided by $36/|H|$.

| Simple dimension | Distinct isogeny classes |
|---:|---:|
| 1 | 1 |
| 3 | 1 |
| 6 | 1 |
| 9 | 10 |
| 18 | 44 |

The sole quadratic type has stabilizer $u\equiv1\pmod3$, giving $\mathbf Q(\sqrt{-3})$. In particular the other imaginary quadratic subfield $\mathbf Q(\sqrt{-19})$ gives no elliptic factor in this particular list. This restriction concerns the route by domination, with no implication against algebraicity on other abelian varieties.

Run `python3 -IB cm_types.py` to regenerate the CSV. Each row lists the simple dimension, multiplicity in this Jacobian, one ordered triple, its type stabilizer and a canonical unit translate of its type. The [script](cm_types.py) checks the weighted dimension sum $6328$ and the complete census of $113\cdot112$ ordered triples.
