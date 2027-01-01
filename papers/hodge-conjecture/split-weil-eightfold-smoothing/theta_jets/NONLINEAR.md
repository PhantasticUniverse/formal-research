# Cubic variations of the degree-five equations

Fix the central nine sections and the first point motion of [the quadratic jet](README.md). We work on the same dense open graphs. Write `01` for the entry $B_{01}$. [Run the exact calculation](verify_nonlinear.py) with `python3 -B verify_nonlinear.py`.

* **01, 01, 02 is repairable.** Changing only the second section corrections suffices. The verifier substitutes the result into all 144 first and 1,224 second restrictions, reconstructs the common normal motion for the affected pairs and solves the repeated cubic coefficient directly. No simultaneous repair of other cubic coefficients follows.
* **01, 02, 03 is impossible in the prescribed rotation characters.** This includes arbitrary first section corrections in those blocks. A mixed-character control below explains the qualification.

## A linear test of a nonlinear system

Use the variables $U,V,N$ of [the cubic formula](BOUNDARY.md). Vary the three first corrections by arbitrary elements of the corresponding restriction kernels. Vary the three second corrections by arbitrary ambient sections in their target blocks. Impose all three projected second equations. There are 123 first and 711 second columns, with a joint homogeneous kernel of dimension 381. Dropping other pair constraints can only enlarge the search. The even rows recover each variation of $N$ uniquely on the open graph.

In these coordinates the cubic target varies by a linear expression and the quadratic expression

$$
 -\sum_{e,i}\delta N_{fg,i}\,D_{w_i}\delta U_e,
$$

with the same row projection as before. The sum runs over positions, so repeated directions count twice where appropriate. The code multiplies the target and changes by 32 to clear the normal-motion denominator. It includes every square term and the sum of both orders for each mixed monomial. Terms with both derivative arrays zero vanish.

Allow **independent coefficients** on these quadratic columns. Any solution of the original system would solve this larger linear system. The ambient third coefficients and the first derivatives of the target have combined rank 139. The quadratic columns add 289 dimensions. A functional with 116 nonzero entries annihilates this entire rank-428 span and takes value one on the scaled target. The verifier checks the pairing by substitution. This excludes even complex solutions in these character blocks.

## Why the unrestricted question survives

In the character notation of the [block calculation](README.md), shift the second character of slot zero by one in the correction for the pair (02,03). Choose the sixth kernel vector in `velocities` after removing redundant restriction columns. Its projected second residual vanishes. In $U_{01}$ allow the opposite shift, using only kernel elements admitting first lifts in all sixteen directions. For each such change $f$ use the corresponding heat correction for the pairs (01,$h$), twice for $h=01$. The verifier checks those restriction identities for every edge. Thus these latter changes contribute zero second point motion.

Linear changes from either shift lie outside the original cubic character. Their product contributes inside it. We solve for a combination of three first corrections which cancels, in this projection, the fixed-jet test (65 entries), the cubic part of the fixed-first test (245 entries before restriction), and the new 116-entry test simultaneously. The lower equations in the original character are unchanged. **A new 47-entry functional still rejects this candidate** even in the original cubic block with the chosen lower terms held fixed.

Averaging the lower coefficients would discard the product. Consequently the equivariant obstruction does not decide arbitrary first corrections, even though averaging was valid in the earlier linear problem. The boundary and flatness questions also remain open.
