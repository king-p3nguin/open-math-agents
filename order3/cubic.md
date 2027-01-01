# A cubic test excludes (6, 7, 12)

Assume the [order-three setup](proof.md), with sector dimensions $6,7,12$. This is a separate exact calculation going beyond the eight quadratic exclusions. It leaves $(7,7,11)$ untreated. The checker uses Python 3.10+ and its standard library. Run `python3 -I -B cubic.py` in this directory. See **cubic.txt** for its output. All arguments are conditional on the stated symmetry, and the calculation has not been formalized in Lean.

## Moments

The quadratic test with option **s** is included unchanged. Retain exactly the same averaging operations. A third moment is the real part of an average of $P_{xy}P_{ab}P_{uv}$. Each matrix element must respect charge and at each site $x+a+u=y+b+v$ as integers, or the moment vanishes. To index the surviving terms, permute sites, reorder the three factors, and optionally reverse all pairs simultaneously, using that $P$ is Hermitian. In this case the verifier uses no complement symmetry.

Multiply the sector trace and single-bit trace equations by $P_{xy}P_{uv}$. Also multiply the entries of idempotence and of the matrix-unit compression equations by a single entry $P_{uv}$. **layers** selects a subset of the resulting relations, with the last site marked for the bit tests. For instance
$$
 \sum_{t=0}^{63}P_{x,t}P_{t+64,y}P_{u,v}=0
$$
uses compression of the matrix unit from 1 to 0 on that bit. The filters that drop equations do not need to be exhaustive.

## Four positive centers

* **P** is the code projection.
* **W** in weight 2 or 5 is $I-2P_{ww}$, where $P_{ww}$ is the principal block at that weight. The weight-five and weight-two indicators each compress to $I/2$ on sector two, so $2P_{ww}$ is a projection.
* **V** in weight 1 is $6P_{11}-I$. On sector one the compression of the weight-one indicator is $I/6$ plus that of the weight-seven indicator. Both sector one and the physical weight-one space have dimension seven. Therefore all seven eigenvalues of $P_{11}$ are at least $1/6$.
* **R** acts as the identity at the marked site tensored with the erasure complement $I-2\operatorname{Tr}_{\rm marked}P$. The orthogonality of the conditional isometries proves positivity.

For any of these centers $M$, take trial vectors of the form
$$
 g=\sum_{x,a,b} c(x,a,b)P_{ab}|x\rangle
$$
with integer coefficients. Restrict $x$ to the relevant layer when needed. Each entry of the real Gram is the average of $\operatorname{Re}\langle g,M g'\rangle$. Its elementary terms use
$$
  \operatorname{Re}(P_{ba} M_{xy} P_{uv})
$$
for row letters $(x,a,b)$ and column letters $(y,u,v)$. This explains the order of the six bits in **letter**. Inserting an identity term gives a Kronecker delta and a quadratic moment. For **R** the bit of $x,y$ at the marked site is the same by construction and the partial trace uses the original pair and the pair with that bit flipped in both strings.

## Integer row generation

At each site fix $a-b-x$, one of $-2,-1,0,1$. For the extreme values there is just one local letter. For 0 and $-1$ the three possibilities at each site form a three-letter alphabet in lexicographic order. The row weights ensure $|a|-|b|\equiv 0\pmod 3$. On a marked site store its letter separately.

For a group of $n$ sites having the same three-letter alphabet, choose a partition of $n$ into at most three rows. Fill these rows with weakly increasing letters, strictly increasing down columns. Start with the sum of the distinct words obtained by permuting letters within rows. Antisymmetrize within every column, then divide the integer coefficients by their greatest common divisor. This construction in **tab** merely chooses vectors. No completeness theorem for tableaux is needed. Take tensor products of the two such vectors and the fixed letters. In **rec** a pair of words is counted by its nine ordered letter multiplicities since the site average identifies all simultaneous permutations in this group. Three bits per multiplicity suffice as there are at most seven sites. The sum over representatives in **make** therefore computes the stated Grams. Deleting identically zero rows and columns and discarding repeated matrices preserve positivity.

## Exact conclusion

Every computational entry has $|P_{xy}|\le 1/2$. Indeed if the diagonal projection $D$ selects the value of one bit at $x$, then $PDP=P/2$, so $P_{xx}^2\le P_{xx}/2$. Positive semidefiniteness bounds an off-diagonal entry by the geometric mean. Thus each moment of degree $j$ has absolute value at most $2^{-j}$.

**D67.json.gz** contains integer multipliers on the 2,398 equalities and 12,093 integer vectors for 2,106 Grams. The checker reconstructs their sum $L$ of equality multiples and nonnegative quadratic forms. Its expansion involves 8,604 coefficients including the constant. Eight times the constant plus the sum of absolute values of the remaining coefficients weighted by $2^{3-j}$ is
$$
 -131266977370665568213.
$$
This implies $8L<0$, contradicting $L\ge0$. The optimization that found the coefficients used floating point. The checker uses only integer arithmetic.

## Independent consistency tests

Run `python3 -I -B cubic_control.py`. One test uses the seven codewords supported on cyclic shifts of a six-element set. For the shift by zero, one string is the singleton at site zero. The other five are the complements of the triples 012, 045, 036, 245 and 136. Give all six strings equal positive amplitudes. The other test uses the 21 complementary pairs from the quadratic control. The script checks charge, disjointness, bit balance and absence of single-bit transitions for both inputs. It then enumerates the moments from their supports and checks all generated equations and positive forms by integer elimination. The rank-seven control tests the same 2,398 equations and 2,106 Grams as the excluded profile, with its own trace and erasure ranks.
