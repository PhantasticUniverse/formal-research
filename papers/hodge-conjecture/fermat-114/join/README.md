# Fermat 114 · Signed Betti join and mixed divisor input

Xavier Butler · 31 December 2026 · AI-assisted research under review

This addresses the finite basis and comparison questions in [TBI's verification of the join](https://github.com/theblobinc/Witness-State-Theory/blob/8899a7b6276097d487eda85be5a8a9641e87622b/labs/wst-hodge-lab/docs/FERMAT114-JOIN-PAIRING-VERIFICATION-20261231.md). The two words are $(1,25,43,57,102)$ and $(39,63,68,80,92)$. Sort their concatenation once to get $\beta=(1,25,39,43,57,63,68,80,92,102)$. Keep that same shuffle for all unit multiples. We use the first-slot Pham marking and the incidence join with multiplicity one.

## What to replay

* [Periods of the link and the tube](period/JOIN.md) and [translated cone intersections](topology/JOIN.md) are two calculations of the same sign. Their local orientation arguments require mathematical review. In sorted order the **cohomology** map on external products of the two Poincaré duals is $114I$. The map on **homology products** is $-114I$.
* [Gram matrix](period/gram.csv) gives the common integer matrix $G$. After multiplication by $114^9$, the cohomology pairings on source and target are $-114G$ and $G$. The adjoint in these bases is $-I$, so the composition is $-114I$. The [matrix check](period/check_join.py) verifies the pairing on the 36-dimensional simultaneous orbit. This finite calculation uses the geometric identification of the basis map.
* The marked input is $(s_0-2s_{19})/114$. Its sorted output has square $1596/114^9$ and signed separator $-72\gamma$, giving $216$ after multiplication by $\gamma$. The untwisted orbit sum has zero signed profile. [The integral profile audit](profile/PROFILE.md) confirms TBI's quotient scalar and distinguishes the full profiles. [One type-two auxiliary](TRANSFERS.md) corrects all 56 signed entries. The same note tracks the three ordered transfers through 108 lines.
* For the [support teams](../ruled/SUPPORT.md), [tensor.csv](tensor.csv) is $2166$ times the rational coefficient matrix in the two separate threefold bases. [The mixed line bundle prescription](MIXED.md) describes the adjoint sections, the cross matrix and the Appell–Humbert construction. It gives a precise input for computing a divisor once the support maps are available.

Run `python3 -IB replay_checks.py` in the [parent directory](../README.md). The expected outputs include both matrices and the [integral witnesses](profile/witness.csv).

**What is missing.** We have not computed the Gysin and cup matrices of the actual resolved support surfaces, produced equations for the mixed divisor and exceptional fourfold surface, or measured the predicted period on such a surface. The arithmetic does not verify the topological arguments or prove a universal proper-support theorem. There is no formal leaf discharge.
