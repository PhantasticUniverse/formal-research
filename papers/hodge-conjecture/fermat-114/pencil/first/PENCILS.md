# No rational generic fibre in any monomial pencil of the first quotient

Take the alpha1 torus from [the ruled source](../../ruled/SOURCE.md), with $\alpha=(1,25,43,57,102)$. For **every nonconstant torus monomial**, the smooth projective models of the geometric generic surface components of its pencil admit a nonzero pluricanonical form. In particular the pencil cannot have rational, del Pezzo or even uniruled generic surface components. For most directions the components are of general type. The statement is birational and allows singular compactifications. It leaves nonmonomial pencils and other constructions open.

## Lattice

Use coordinates $x_0,\dots,x_4$ up to common scale in the hyperplane $\sum x_i=0$, with $x_4=1$ on the torus. The extra character $w$ has $w^{114}=x_0 x_1^{25}x_2^{43}x_3^{57}$. Thus the ambient four-torus has character lattice
$$
 M=\mathbf Z^5_{\sum=0}+\mathbf Z(\alpha/114-2e_4),
$$
where $e_i$ are the standard coordinate vectors. Its dual lattice consists of integer vectors $n$ modulo constants with $n\cdot\alpha=0\bmod114$. The Newton simplex has vertices $e_i-e_4$. This also covers all monomials in TBI's affine coordinates $A,B,C,Y$, since the monomial maps are inverse on the tori.

For a primitive pencil direction $d\in M$, use the quotient character lattice $M/\mathbf Z d$ on a general fibre of the torus character. Nonprimitive expressions amount to taking powers on the base. The Newton polytope $P$ of the restricted equation is the projected simplex, of dimension three. Coincident vertex images have nonzero combined coefficient generically, since the terms differing by a multiple of $d$ acquire distinct powers of the pencil parameter. All face equations, including the full equation, are smooth on their tori for general parameter. Indeed each comes from restricting a face equation of the original simplex. Such an equation is smooth by affine independence. Restrict the pencil map to this smooth locus and apply generic smoothness, with empty generic fibre allowed. There are only finitely many faces.

Normalize each nonzero dual vector by $\min n_i=0$. A rational barycentric tuple $\lambda$ of sum one projects into the Fine interior precisely when
$$
 n\cdot\lambda\ge1
 \quad\text{for every such }n\text{ with }n\cdot d=0.
 \tag{1}
$$
This is the distance from the supporting hyperplane measured in the lattice, since the minimum on the vertices before translating by $-e_4$ is zero. It suffices below to produce one tuple, always strictly positive.

## A certificate with no search bound on the direction

Write the tuple as $\lambda=t/\sum t_i$ with positive integral weights. To calculate its bad normals, enumerate the finitely many $n$ with $0\le n_i$, $\min n_i=0$, $n\ne0$, $n\cdot\alpha\equiv0$, and $n\cdot t<\sum t_i$. Call a bad normal relevant if it annihilates $d$.

At $t=(1,1,1,1,1)$ even the weak cutoff $n\cdot t\le5$ gives only $2e_3,4e_3$. Therefore if $d_3\ne0$, all inequalities are strict. Otherwise work with $d_3=0$ and put
$$
 p=(3,1,2,0,0),\quad q=(0,1,5,0,1),\quad
 r=(1,5,0,0,1),\quad s=(0,6,0,0,3).
$$

| Start or known relevant normal | Try $t$ | All bad normals |
|---|---|---|
| Start | $(1,1,1,4,1)$ | $p,q,r$ |
| $p$ | $(3,1,3,8,1)$ | $r,s$ |
| $q$ | $(1,1,2,6,2)$ | $p,r$ |
| $r$ | $(1,2,1,5,1)$ | $p,q$ |

If a second trial fails, the two relevant normals together with $d_3=0$ and $\sum d_i=0$ determine a line. The following final weights work on each resulting line.

| $d$ up to rational scale | $t$ |
|---|---|
| $(3,-1,-4,0,2)$ | $(8,4,1,15,2)$ |
| $(4,-14,1,0,9)$ | $(3,1,3,8,1)$ |
| $(16,1,4,0,-21)$ | $(1,6,5,19,7)$ |

The [standard-library checker](check_pencils.py) verifies the lists, directions and final inequalities. Use Python 3.9 or newer with assertions enabled.

## Why the certificate obstructs ruling

Here is a direct use of (1) that avoids a classification of toric hypersurfaces. Put $m=\sum t_i$, let $u$ be the projected point with these weights, and write $f$ for the restricted Laurent equation. Then $mu$ is integral. Choose a smooth complete refinement of the normal fan of $P$. On the corresponding threefold let $\Omega$ be the invariant logarithmic volume form. The tensor
$$
 \chi^{mu}(\Omega/f)^{\otimes m}
$$
has order $m(\langle u,n\rangle-\min_P\langle -,n\rangle-1)$ on the boundary divisor of primitive ray $n$. This is nonnegative by (1). Indeed each logarithmic volume contributes a simple pole and the order of the Laurent polynomial is the minimum of its exponents. Face smoothness makes the closure of $f=0$ smooth and transverse to the toric strata. Adjunction restricts the tensor to a regular $m$-canonical form on the closure, nonzero on every component because on the torus it is a Laurent unit times the tensor power of the ordinary residue. Thus a nonzero pluricanonical section exists with $m\le38$. A smooth projective uniruled surface admits none, as pullback through a resolved generically finite map from a curve times a projective line shows.

For $d_3\ne0$ one obtains strict inequalities on all rays. A small rational neighbourhood of $u$ then works on the same finite fan. Clearing a common denominator, ratios of these sections give three independent torus characters up to finite index, a generically finite map on the torus and hence on every hypersurface component. This gives general type. For $d_3=0$ the two normals $2e_3$ and $2(\mathbf1-e_3)$ force $\lambda_3=1/2$. No general-type conclusion for those directions is needed.

The same reasoning passes to a further torus projection of dimension two, since its dual normals are a subset of those already tested. Hence even projection to a two-dimensional monomial base cannot have rational generic curve components. None of these obstructions conflicts with the existing generically finite ruled source, whose family parameter is not a monomial projection.
