# A pair condition that does not force separability

Take the real magic basis of two qubits (a singlet and its three translates by i times a Pauli). The Hermitian one-site generators span the imaginary skew matrices in that basis. A pure encoder with four slices $B_a\colon\mathbf C^{25}\to\mathbf C^{32}$ therefore satisfies
$$
    B_a^*B_b=B_b^*B_a,\qquad\sum_a B_a^*B_a=I_{25}.
$$
Consequently $D=[B_a^*B_b]$ is positive, fixed by transpose on the first factor, has partial trace $I_{25}$ and rank at most 32. Even equality of rank and the strongest possible second-moment concentration for the complementary hole do not imply that D is separable.

Here is an exact example. Let $a=(1+\sqrt5)/2$, $b=1/a$, so $ab=1$ and $a^2+b^2=3$. In $\mathbf C^3\otimes\mathbf C^3$, written as 3 by 3 matrices, take the projection J onto
$$
  I_3,\quad aE_{12}+bE_{21},\quad aE_{23}+bE_{32},\quad aE_{31}+bE_{13}.
$$
These vectors are orthogonal and their squared norms are 3. Thus J is one third the sum of their outer products. Transposing the first factor exchanges each off-diagonal term of the first outer product with the corresponding cross term in one other outer product. Their coefficients coincide since $ab=1$. Both partial traces of J are $4I_3/3$.

There is no nonzero rank-one matrix in this span. All diagonal entries of a matrix in the span agree, say with value c. For a rank-one matrix, the products around both directed three-cycles equal $c^3$. In this span one product is $(a/b)^3$ times the other, hence $c=0$. Each product of transposed entries is then zero by the two by two minors. Those two entries are proportional with nonzero ratio, so both vanish. In particular J cannot be separable, since a nonzero sum of positive product operators has a product vector in its range.

Split the logical 25-space into seven triples and four lines. Use $3J/4$ on each triple with the auxiliary 3-space included in the first three coordinates of the 4-space. On each of the four lines take a real unit-vector projection in the auxiliary space (for example onto the last coordinate). The resulting direct sum D has partial trace $I_{25}$, is fixed by first transpose, has rank 32 and is entangled by local compression to a triple. Factor D as a Gram matrix with 32 rows to get the four slices. The operator $T=\sum_a B_a B_a^*$ has the same nonzero eigenvalues as D. Therefore $I_{32}-T$ has four zeros and 28 eigenvalues equal to $1/4$, attaining the lower bound $7^2/28$ on its squared Hilbert–Schmidt norm from rank and trace alone.

The example solves the compression conditions only on the chosen pair. The other five sites remain unconstrained. This is an obstruction to a possible proof strategy, not an example of a seven-qubit code.
