# Consequences for several gates

Work conditionally on a seven-qubit code of dimension 25. Use arbitrary local bases. A pair is called active here if its algebra of preserving operators is larger than the scalars. The [two-site commutant theorem](https://github.com/OpenRSI-Foundation/physics-commons/issues/13116), [parity exclusion](../parity/proof.md) and [swap certificate](proof.md) show that each active pair admits a change of its two bases in which the algebra is the span of the identity and the ordinary swap, with code-sector dimensions 6 and 19. The antisymmetric sector is the singlet tensored with an optimal five-qubit code $Q$ on the remaining sites. In particular one active pair implies purity.

## Two facts about the optimal five-qubit code

Use the [five-qubit classification](../five/proof.md) and take its representative $Q_0$. The Pauli labels in its support span a group $G$ of order 32 modulo phases. The centralizer in Pauli labels equals $G$ and the smallest nonzero weight in $G$ is three.

1. On any two sites the only operators commuting with $Q_0$ are the scalars. Indeed expand in Pauli words on the pair. For two distinct such words $u,v$, the Pauli supports of their commutators with $Q_0$ are disjoint. Overlap would give $u+v\in G$, impossible by weight. A commuting sum therefore has each word in the centralizer, forcing only the identity.
2. Its local product group modulo one-site phases is exactly $G$. On the four sites other than $i$, its full-support tensor of weight four is a sum of three nonzero signed pure tensors in orthonormal axes. Flatten along any two of the four slots. Its image is spanned by three matched tensor products of axes. The only nonzero simple tensors there are multiples of the three displayed ones, by the rank of a diagonal matrix. Hence rotations preserving the four-site tensor are signed axis permutations at each included site. Varying $i$ gives the same conclusion at every site. The check of all $6^5$ unsigned permutations respecting the five-site label support leaves only the identity. The proper diagonal sign rotations are implemented by Paulis, leaving the stated centralizer.

Run `python3 -I -B product.py` in this directory for the finite claims. These facts hold in the corresponding local bases of every optimal $Q$.

## The pattern of active pairs

There cannot be two disjoint active pairs. A preserving operator on the second would preserve the singlet sector of the first and commute with its five-qubit projector, contrary to fact 1 for a nonscalar operator.

For two adjacent active pairs, put the first swap in ordinary form. Keeping the middle basis fixed, choose the outer basis of the second to make its swap ordinary as well. This is possible since the singlet is fixed up to phase by simultaneous rotations. The swaps generate all permutations of the three sites, so the third pair is active too. Any further pair is disjoint from at least one edge of this triangle. The only possibilities for the set of active pairs are consequently the empty set, a single pair or a triangle.

## Local product symmetries in the presence of one active pair

Every local product symmetry normalizes the algebra on the chosen pair. It preserves the unique rank-one projection in that algebra, hence the singlet. Its factors on the two sites must be the same projective unitary. Its restriction on the remaining five sites preserves $Q$. Restriction has trivial projective kernel. Indeed, a product in the kernel is supported on the pair and belongs to the span of the identity and the swap. In the singlet basis every member of that span has the form $aI+b(XX+YY+ZZ)$. A tensor product has coefficient matrix of rank one in the two local Pauli bases, forcing $b=0$.

It follows by fact 2 that the local product group embeds in the elementary abelian group of rank five. On the pair, the common projective factors are a commuting family of rotations of order dividing two. Distinct nontrivial such rotations have perpendicular axes. Thus, after a common rotation there as well, this entire group is represented by Pauli products. In particular any local product symmetry of order three or greater forces scalar preserving algebras at all pairs.

These conclusions do not rule out the single-pair or triangle case. They concern operators on designated sites. An arbitrary permutation of the seven sites composed with local rotations is a different type of operation.
