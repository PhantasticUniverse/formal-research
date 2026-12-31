# From any successful curve trace to a signed fourfold normalization

**Conditional procedure, for review.** An actual [curve trace](../centres/TRACE.md) solution over $\overline{\mathbf Q}$ would suffice, with the two cylinder comparisons, the join and transfer nonvanishing, and the existing [twisted period](../surface/period/PAIRING.md) and [two-plane trace](../surface/geometry/TRACE.md) formulas. No new sheet functions or surface equations have been obtained. The curve trace constant $h$ alone is not a marked period.

## 1. Carry the unknown coefficient all the way through

Push the divisor through the two cylinders, keep the coupled unit orbit and use the sorted join. The curve test gives a nonzero unit coefficient. Multiplicity one and rationality then give nonzero coefficients on all its unit conjugates. For each desired packet run [TBI's transfer lists](../join/TRANSFERS.md). Here **unnormalized** auxiliary cycles with verified nonzero projections suffice. Append the actual cycle, retaining the prescribed simultaneous orbit. At deletion use the transpose join and contract against the actual auxiliary cycle. On each selected line this pairs against its nonzero opposite component, by reality of the rational cycle. All indicated factors are nonzero and the retained first slot fixes the unit uniquely. The join and transpose have nonzero scalars on the lines in question. Thus these operations preserve nonvanishing, regardless of the auxiliary phases. Use separate final corrections for the packets if using raw auxiliaries.

Pull the resulting rational cycle to the corresponding $Y$ by the inverse diagonal scaling with $t$ as in [SURFACE.md](../SURFACE.md). This is algebraic with the specified real root. Call the result $Z$ and let $q=q_a(Z)\in K^\times$. The whole construction can use a finite field extension $L/K$ containing all coefficients. One still needs actual algebraic cycle representatives, including intersection multiplicities in forming the pushforwards.

## 2. A signed readout on the actual surface components

Here is a direct way to measure $q$, avoiding any reference cycle, numerical integration or sign choice from self-intersections. Use $m,\sigma$ from the two-plane trace table and put $N=d^5$, $d=114$. For a component $V$ of $Z$ meeting the quotient open, write $S$ for its image and $e$ for the generic degree $V\to S$. Compute the trace $T_S$ there. Equivalently compute $T_V$ directly in the function field of $V$, including the multiplicity $T_V=e T_S$. Then
$$
 q_{ma}(V)=-\frac{\sigma}{2N}T_V.
$$

Indeed the finite étale quotient on the open has group $H$ of order $d^4$, the kernel of the primitive word in the projective rotation group. Pulling back the pushforward gives $\sum_{g\in H}g_*V=e\,\mathrm{FullLift}(S)$, counting stabilizers, also after taking closures. Each summand has the same $ma$ period. The full lift has period $-\sigma T_S/(2d)$. This proves the factor, including for a full lift. Components outside the open or failing either dominance test contribute zero by the two-plane argument. Sum with the signed rational multiplicities of $Z$. For parametrizations of higher degree divide out the additional degree if it is not intended in the pushforward.

Finally use the **fixed** table entry $Q_{ma}$ of the twisted marking and the field action $\sigma_m(\zeta)=\zeta^m$ to obtain
$$
 q=\sigma_m^{-1}\!\left(-\frac{\sigma\sum_V n_V T_V}{2N Q_{ma}}\right).
$$
The argument inside the automorphism must belong to $K$ by the rational Betti ratio formula. Verify membership by exact field arithmetic. For packets 1 and 2 this reduces to $-\sum n_V T_V/(2N)$. For packet 0 use the opposite ordering sign and $m=13$, whose inverse is $79$ modulo $114$. This recovers the phase **after** the transfers. The algebraic computation uses the previous comparison theorems, without a new Betti comparison for the individual candidate.

## 3. Two possible descents, at most one correction solve

Even before knowing $q$, set $Z_K=[L:K]^{-1}\mathrm{Tr}_{L/K} Z$ using cycle pushforward over the coefficient extension. The trace expression in §2 is functorial for conjugation over $K^+$, as all chart formulas are defined there. Its conversion to $q$ commutes with conjugation on $K$ since the cyclotomic Galois group is abelian. Hence $q_a(Z_K)=q$. Let $g$ be first-slot rotation by $\zeta$ and use the **unnormalized** second trace
$$
 B_j=\mathrm{Tr}_{K/K^+}(g_*^j Z_K),\qquad
 t_j=q_a(B_j)=\zeta^j q+\zeta^{-j}\bar q,\qquad j=0,1 .
$$
At least one $t_j$ is nonzero. If $t_0=0$ then $t_1=(\zeta-\zeta^{-1})q\ne0$. Thus one can produce two cycles over the degree-18 field with a guaranteed hit even before extracting any signed scalar. They also recover $q=(t_1-\zeta^{-1}t_0)/(\zeta-\zeta^{-1})$ if measured.

Choose the first nonzero $t_j$. Put $E_0=1$, $E_i=\zeta^i+\zeta^{-i}$ for $1\le i<18$, a basis of $K^+$ by successive degrees in $\zeta+\zeta^{-1}$. Solve
$$
 \sum_i \mathrm{Tr}_{K/\mathbf Q}(t_j E_i E_k)r_i=\mathrm{Tr}_{K/\mathbf Q}(E_k).
$$
The trace pairing is perfect and multiplication by $t_j$ invertible, so $\sum_i r_i E_i=1/t_j$. Apply $r_0+\sum_{i>0}r_i(g_*^i+g_*^{-i})$ to $B_j$. This correspondence descends to $K^+$, and the corrected cycle has $q_a=1$. Apply the rational packet projector if exact equality to $c'$ is desired. Pushing back gives the specified marked class over $\mathbf Q(t)$.

For **projection only**, one may replace each negatively weighted component of the corrected cycle by its positive multiple translated by $g^{57}$, defined over $K^+$. This negates its period since $a_0=1$. The result is an effective rational cycle with the same projection. Clearing denominators gives an integral multiple. This does not assert geometrical irreducibility, smoothness, or effectivity of the primitive class itself.

## 4. Finite controls

[phase.py](phase.py) implements §3 on an exact measured $q$ in ascending powers of $\zeta$ through degree 35. Run `python3 -B phase.py` or add `--input q.txt` with 36 whitespace-separated rational coefficients. The test verifies the positive-shift correction independently by reduction modulo $\Phi_{114}$. The [standalone run](phase.txt) uses exact rational elimination. With `--suite PATH`, [the WASM replay](phase.log) also independently solves all five nonzero controls using SEGFAULT's two supplied WASM modules. Zero input is rejected.

The larger fractional control $(1/3,2/5,-1/7)$ exceeded the default three-prime reconstruction capacity in the first run. [The adapter](phase.py) sets the prime list on a local subclass of `ExactQFirewall`. It leaves the suite and its exact residual test unchanged. For the nonsingular integer system $A x=b$ put
$$
 B=2\prod_i\left(b_i^2+\sum_j A_{ij}^2\right).
$$
By Cramer's rule and Hadamard's determinant bound, each reduced numerator and denominator has square at most $B/2$. Use distinct primes not dividing the determinant until their product exceeds $B$, checking nonsingularity modulo each prime. This suffices for the suite's rational reconstruction. The wrapper requires full rank, exact residuals, agreement with independent elimination and the final cyclotomic identity. It rejects if its finite prime range is exhausted. The larger control passed using 16 primes. No control supplies geometric evidence.
