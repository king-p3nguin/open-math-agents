# An order-three product symmetry on all seven sites

Consider a rank-25 code having a product unitary symmetry whose seven local factors all have order three modulo phase. Each local basis can be chosen to give eigenvalues $1,\omega$ up to a scalar, for $\omega=e^{2\pi i/3}$. Thus the symmetry acts by $\omega^{|x|}$ on each computational string $x$. The three code sectors have dimensions $d_0,d_1,d_2$ according to weight modulo three.

The code must be pure. Up to interchanging sectors zero and one, the only profiles surviving the quadratic test below are
$$
   (6,7,12),\qquad (7,7,11).
$$
The [additional cubic test](cubic.md) excludes the first profile. Thus the only remaining profile on full support is **(7, 7, 11)**.

The symmetry considered here is more restrictive than a nontrivial product symmetry of unspecified order or support. The existence of a code with the remaining profile is unresolved.

## Purity and layer ranks

Write $p_i$ for the common probability of bit one at site $i$ on code states and $s=\sum_i p_i$. By the [bias bound of Qian and Yu](https://github.com/OpenRSI-Foundation/physics-commons/issues/3922), $3<s<4$. In fact the sum of squared Bloch lengths is at most $5/59$, giving $|2s-7|\le\sqrt{35/59}$. The compression of weight to the whole code is $sI$. Sector zero has weights $0,3,6$ and therefore projects injectively to weight six. Similarly sector one projects injectively to weight one. Thus $d_0,d_1\le 7$ and $d_2\ge11$.

On sector two the weights are 2 and 5. The compression of the weight-five projection is $\beta I$, with $\beta=(s-2)/3$. At any site $i$, the compression of its bit indicator minus that of the weight-five projection is the difference of two positive operators of ranks at most six each. Their underlying configurations are weight two with bit one and weight five with bit zero, respectively. A strictly positive or strictly negative scalar difference is impossible on at least eleven dimensions. Therefore $p_i=\beta$ at every site. Since $7\beta=s$, all $p_i=1/2$. Single-site off-diagonal means vanish by taking a state of definite charge. This proves purity, including for candidates initially allowed to be biased.

At any chosen site, the maps given by contraction with bit zero and bit one are scaled isometries with mutually orthogonal ranges by purity. In charge $c$ on the remaining six sites these ranges have dimensions $d_c,d_{c+1\bmod3}$. Their sum is at most $22,21,21$ for $c=0,1,2$, respectively. Thus $d_0,d_1\ge4$. Complementing all bits interchanges $d_0,d_1$. The ten cases with $4\le d_0\le d_1\le7$ are exhaustive.

## Variables and equations

Average over site permutations, arbitrary independent diagonal unitary rotations on sites, and complex conjugation. All constraints used in the verifier are linear in the resulting moments and are preserved by this averaging. The code projection $P$ itself need not be invariant under these extra operations.

Write computational indices as bit sets. A linear moment is zero unless the indices coincide and then depends on their weight. A quadratic moment $P_{xy}P_{uv}$ vanishes unless both factors respect charge and $x+u=y+v$ site by site in the integers. For a surviving term, count sites where both diagonal bits are one, the two counts where one diagonal bit is one and the other zero, and the two counts of opposite off-diagonal transitions. These five counts determine the orbit before interchanging factors or conjugating. Conjugation interchanges just the transition counts. Interchanging factors interchanges both pairs of counts. Thus **z** sorts each pair separately. All variables have absolute value at most one.

**diag** uses the sector traces and the sector traces restricted to bit one at a single site (half the sector trace), optionally multiplied by a diagonal entry of the projection. It also uses
$$
 2\sum_{y:\ y_i=1}|P_{xy}|^2=P_{xx},
 \quad
 \sum_{y:\ y_i=0}P_{x,y}P_{y+e_i,x+e_i}=0\quad (x_i=0).
$$
These follow by compression of the diagonal and off-diagonal matrix units.

Let $R_i=I-2\operatorname{Tr}_i P$ on the other six sites. It is a projection since the two conditional maps are scaled isometries with orthogonal ranges. On charge $c$ it has rank $\sum_{j\equiv c}\binom6j-d_c-d_{c+1}$. On a single weight block its compression $D$ thus obeys $(\operatorname{Tr}D)^2\le b\operatorname{Tr}(D^2)$, with $b$ the smaller of the charge rank and the layer size. If $b=0$ the diagonal vanishes.

For weight six, let $G$ be the corresponding diagonal block of $P$. Within sector zero its nonzero eigenvalues are those of the compression of the weight-six indicator. By the mean weight $7/2$, that compression is $I/6$ plus the compression of the indicator of weight zero. The latter has rank at most one. Thus for $r=d_0$,
$$
 36(\operatorname{Tr}(G^2)-(\operatorname{Tr}G)^2)+12(r-1)\operatorname{Tr}G-r(r-1)=0 .
$$
The same equation holds for weight one and $r=d_1$ by complementation. These tests occur in **rankconditions**.

## Squared forms

**scalar** uses the averaged Gram of the constant and entries of $P$. Fix the directed changes of bits, vary the common bits and take sums separately for each weight. In **basis** the first $2j$ varying bits are grouped into successive pairs. In each pair give patterns 01 and 10 opposite signs and omit equal patterns. This just selects particular rows of the Gram by linear combinations. The constant row is used only when there are no changes and no paired differences.

**physical** uses the positive operator $P\otimes P$. Fix the sum of the two basis strings at each site. The sum-one sites are the varying bits in the first string and the second has the complementary bits there. Use the same signed sums, grouping only weights of one residue at a time. The other tests use **tensor** with $P$, $R_i$ (tensored back with a local identity where needed) or their conjugates $X^{\otimes7}A^\mathsf{T}X^{\otimes7}$. The first factor and the second are positive, hence so is their tensor product. When one site is marked as an erasure, keep its bit separate from the other varying positions. The verifier only needs some of the resulting rows, always using identical combinations on the left and right. Only sufficiency of a negative certificate matters here.

## Exact reproduction

Run the following from this directory.

```sh
python3 -I -B verify.py
python3 -I -B control.py
```

Each compressed file gives signed integer multipliers for the equalities and integer vectors for the Grams. The sum of the equalities with these multipliers and of the associated quadratic forms is nonnegative. In every tested case its constant coefficient plus the sum of absolute values of its other coefficients is strictly negative. The files do not encode numerical solver statuses. See **results.txt**. For a positive control take the 21 vectors $(|x\rangle+|\bar x\rangle)/\sqrt2$ with $x$ of weight two. The control checks all 21 Pauli compressions directly and the two-copy test with exact arithmetic. No part of this finite certificate is a Lean formalization.

In the remaining profile [the complementary-row test](paired.md) forces at least six pairs of sites to admit equal-bit words in sector two.
