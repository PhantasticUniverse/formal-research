# All balanced six-words at degree 114

The [standalone checker](census.py) finds **43,677 sorted words** representing **28,727,051 ordered words**. Here a word indexes a primitive middle cohomology character. Its six entries are in $1,\ldots,113$ and sum to $342$ after multiplication by every unit modulo 114, taking positive residues. This includes characters of smaller order. Restricting to entries jointly coprime with 114 gives 37,050 sorted and 24,711,840 ordered words. The ambient hyperplane square is outside these counts.

| Coefficient of $p(\beta)$ | $\lambda$ | Sorted | Ordered |
|---:|---:|---:|---:|
| $-1$ | $-2$ | 54 | 38,880 |
| $0$ | $0$ | 43,569 | 28,649,291 |
| $1$ | $2$ | 54 | 38,880 |

In the conventions of TBI's signed profiles and `join/profile/PROFILE.md`, the integer coefficient is $L\cdot p(v)/9=\lambda(v)/2$. It is positive on $\beta=(1,25,39,43,57,63,68,80,92,102)$ and negative on $(23,41,64,66,71,77)$. The 108 exceptional sorted words give exactly three orbits under unit multiplication followed by sorting. Their least representatives are
$$
 (1,7,78,79,86,91),\quad (1,13,43,72,103,110),\quad (1,13,43,80,102,103).
$$
Each orbit has 36 elements. The sign changes by the quadratic character modulo 3.

## Counting without enumerating ordered six-tuples

For an unordered triple $a$ with repetitions, form the vector of translated integer sums for the 18 units below 57. The other sums are redundant by negation. A balanced word has the form $(a,-b)$ up to permutations within each half, where the two signatures agree. There are 246,905 triples and 196,951 signatures. Processing just one first-coordinate sum at a time bounds the working storage.

For the ordered count, weight each triple by its multinomial count. Cross the score histograms in each bucket, using the **difference** of scores since $b$ is negated. For sorted words, write the two halves in increasing order as $a$ and the reversed negatives of $b$. The boundary condition $\max a+\max b\le114$ gives each globally sorted word once, including ties. Reweighting by the six-letter multinomial independently recovers the ordered count in each row.

## From the lattice calculation to actual words

The checker verifies the two profile minors $+1,-1$ and the rank-18 age matrix by a nonzero complementary minor. Thus the 37 four-letter rows $R_{2,j},R_{3,j}$ and $p(\beta)$ are an integral basis of the signed age kernel. It verifies the four-letter score vanishing by grouping pairs and reconstructs **every sorted six-word** by inverting the unimodular minor. For each negative coefficient use copies of the letterwise opposite generator. Let $W$ be the resulting concatenation.

Equality of signed profiles means that the multiplicity difference $v-W$ takes the same value at $j$ and $114-j$ for $1\le j<57$. At 57 it is even since both words have even length. Positive differences therefore prescribe pairs to append to $W$, and negative differences prescribe pairs to delete after a permutation. The calculation checks actual multiplicities including 57. If there are no generators, begin with the first needed pair. On six-words the largest temporary word length in this construction is 138. These lengths are upper bounds for this particular procedure.

## Scope of the deduction

For any positive even length, the translated age condition puts the profile in the same integer kernel. The multiplicity argument above still applies. This is a general argument, whereas the counts and the bound of one copy of $\pm\beta$ are specific to length six. For example two concatenated copies of $\beta$ have coefficient two.

The geometric implication needs the algebraicity of the $\beta$ character line and its conjugates, together with the nonvanishing of the algebraic join on the indicated primitive tensor lines and of its transpose on pair deletion. For the six-word case, begin with the signed $\beta$ generator when present, so all subsequent joins append only points or surfaces as in `join/TRANSFERS.md`. In the all-length case one also needs the corresponding join statement for appending eightfolds whenever multiple copies occur. The four-letter generators are algebraic by Lefschetz $(1,1)$, and the two-letter generators use reduced point classes. Work over the cyclotomic coefficient field on individual character lines. Contract a deleted pair with a nonzero opposite character, using the perfect pairing even for $(57,57)$. Permutations preserve nonvanishing. For rational classes descend by scalar extension of the rational span of cycle classes, which avoids counting stabilizers as distinct characters. The census itself supplies neither a geometric seed nor a proof of the join statements.

Run `python3 -IB census.py` for the [recorded output](census.log). Add `--witness 1 7 78 79 86 91` to print the signed generators and pair operations for that word. The optional witness accepts any balanced positive even length.
