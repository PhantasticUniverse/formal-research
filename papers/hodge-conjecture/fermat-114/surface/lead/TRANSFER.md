# Cross-check of TBI's ten-entry transfer

The [short-transfer note in TBI's repository](https://github.com/theblobinc/Witness-State-Theory/blob/4128e114465c91b5fd2e9eb548712a7597822569/labs/wst-hodge-lab/docs/CHATGPT-FERMAT114-SHORT-GEOMETRIC-TRANSFERS-20261231.md) starts at the ten-entry word
$$
 b=(1,25,39,43,57,63,68,80,92,102)
$$
on $X^8$. The twelve-entry word in the [four-curve argument](../../FERMAT_114.md) is a different input on $X^{10}$. Both sources use the name beta. Their maximum lengths should be compared only together with the starting class and the order of joins and contractions.

[tbi_transfer.py](tbi_transfer.py) checks the three identities from that note in its displayed order and gives [explicit slot permutations](../../logs/tbi-transfer.log) at lengths 26, 18 and 14. The same permutations work for all 36 units. With the corresponding ordered left and right blocks in the code, read the printed list as the indices of the **right** slots in **left** order. Indices start at zero and repeated entries are matched in order.

TBI already derived the auxiliary intersections by counting translates in its [standard divisors note](https://github.com/theblobinc/Witness-State-Theory/blob/c26c562ce136278bc50c09f830fafced772e20fe/labs/wst-hodge-lab/docs/FERMAT_114_EXPLICIT_STANDARD_DIVISORS.md). Here is a separate Jacobian check using the [two local curves](../../AUXILIARIES.md) and their conventions for $C$ and coordinate order. For $p=2,3$, put $n=114/p$ and $j=a\bmod n$ with $0<j<n$. For every such $a$ between 1 and 113, the coefficients in those conventions are
$$
 L_{B_2(a)}=(-1)^{1+\lfloor a/57\rfloor}740772\,i C^{57-j},
 \qquad L_{B_3(a)}=493848\, C^{38-j},
$$
using the respective remainder in each formula. The program expands the exact determinants, checks every one of the 112 and 111 values respectively and evaluates the opposite coefficient in the **same** slot order. The product is $n\,114^5$, giving opposite intersection $-n$ by the cited intersection formula. This supplies the auxiliary normalizations for these three transfers.

A concrete instance is the third transfer. Append point pairs $(11,103)$ and $(13,101)$ to $b$, permute by the third list and contract with the opposite projections of the type-three curve at 25 and type-two curve at 11. Use the [normalized inverse](../../audit/transfer/AUDIT.md) for the join factors and divide the respective opposite divisor projections by $-38$ and $-57$. Orbit descent sums the coupled unit translates. This still requires an actual input cycle for $b$ with nonzero projection. None of the multiset checks produces that input.
