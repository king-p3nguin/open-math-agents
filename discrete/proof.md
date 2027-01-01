# Six independent Pauli symmetries are impossible at rank 25

Suppose six independent tensor products of Paulis preserve a seven-qubit distance-two code of dimension 25. A single choice of local bases is allowed before specifying these Paulis. Independence is over the binary field, modulo scalar phases. The symmetries need only preserve the space. They may act nontrivially on the logical information.

Each pair of them commutes. Otherwise two invertible anticommuting operators would restrict to a space of odd dimension, contradicting multiplicativity of the determinant. Call their binary span S. The code is pure by [Qian and Yu, Theorem 2](https://github.com/OpenRSI-Foundation/physics-commons/issues/3922). One can also use just their Theorem 1. If some site's factors do not commute, the one-site density there is scalar, so all are. Otherwise all six products are diagonal in local bases. Their joint sectors are pairs of strings related by one fixed bit flip mask. Every occupied pair must differ at every bit since each marginal has full rank. If all sites have nonzero bias, the preferred string is determined by the seven marginal biases, and only one pair is possible.

## Listing the symmetry groups

Extend S by one commuting Pauli to a maximal isotropic subspace. This is possible by the nondegenerate alternating commutator form in dimension 14. Such a subspace is locally Clifford equivalent to
$$
  G=\{(a,\Gamma a):a\in\mathbf F_2^7\}
$$
with $\Gamma$ the adjacency matrix of a simple graph. To see this, maximize the rank r of the X part of a generator matrix by local Hadamards. Choose r pivot columns and row reduce. The remaining rows have zero X part. They vanish also on all nonpivot Z columns, since otherwise one Hadamard increases r. Commutation with the pivot rows then sets their remaining Z columns to zero, so r is seven. Once the X part is the identity, the Z part is symmetric. Local phase gates remove its diagonal.

Relabeling vertices and toggling all edges among the neighbors of one vertex preserve this equivalence. For the latter, keep the X generator at the chosen vertex, apply a quarter turn about X there and a quarter turn about Z at its neighbors, and add the chosen generator to every neighboring generator. The resulting binary rows give exactly the toggle. The program exhausts the $2^{21}$ graphs with a breadth-first search using the toggles and adjacent vertex swaps. Within each representative take all nonzero u and impose $a\cdot u=0$. The default run omits groups containing weight one or two by purity and the [two-site exclusion](../parity/proof.md). Passing the argument **full** disables this omission.

For an optional isomorphism reduction, project each triple $(e_i,\Gamma e_i,e_i+\Gamma e_i)$ to the quotient by u. These are the three one-site syndromes in the dual of S. Two lists are identified only after exhibiting a linear bijection of the duals taking the seven triples to each other up to site and within-site permutations. Every within-site permutation is a one-qubit Clifford action up to signs. The three commutator values at a site determine the Pauli there, so the bijection on duals gives a physical equivalence of the groups. The numerical invariants in **Flat** only restrict which isomorphisms to try.

## Why a finite graph suffices for complex codes

Let $|G\rangle$ be the common positive eigenstate of the seven standard graph generators. Use the orthonormal graph basis $|s\rangle=Z^s|G\rangle$. Each joint sector of S has the ordered basis $(|s\rangle,|s+u\rangle)$, choosing the representative with bit p zero at the first nonzero bit of u. The code decomposes as a direct sum of subspaces of these two-dimensional sectors.

For an error $X^a Z^b$ let $t=\Gamma a+b$. Up to a scalar depending on the initial sector, this error acts by
$$
   s\longmapsto s+t+t_pu,\qquad L=X^{t_p}Z^{a\cdot u}
$$
in the chosen bases. Indeed the relative phase on the two strings is $(-1)^{a\cdot u}$. A factor of i on the physical Y is immaterial. Detection means that on every such edge the transported subspace and the target subspace are orthogonal.

A sector of dimension two requires all its neighbors to be empty and cannot have a loop. For each sector of dimension one let v be the real unit Bloch vector of its line. An edge between occupied lines implies $v'=-R_Lv$, with $R_L$ a diagonal matrix of signs from Pauli conjugation. This includes loops and multiple edges. In each connected component choose a nonzero coordinate of one vector. That coordinate has the same nonzero magnitude everywhere in the component. Replace every vector in the component by the signed coordinate unit vector in that direction. All equations persist. Thus one may use the six signed Pauli eigenlines, with different axes allowed in different components. A two-dimensional sector can use any opposite pair.

Make the 384 possible lines vertices, remove those violating loops, and join pairs exactly when they are compatible. In one sector only opposite lines of one axis are compatible and only if there is no loop. Between sectors all errors taking one to the other must meet the orthogonality test. A dimension-25 code would now give a 25-clique.

## Reproduction

Compile **check.cpp** with a C++17 compiler supporting the GCC bit intrinsics. Run the executable in this directory.

```sh
g++ -std=c++17 -O3 -o check check.cpp
./check
```

The clique test partitions each current candidate set greedily into independent sets. It branches in reverse order, bounding the remaining clique size by the number of colors on the current prefix. At the root, one line of the first used axis can be placed at syndrome zero with positive sign. Translation by a physical Z product and a Pauli commuting with S realize these operations. Equivalently the graph constraints depend only on syndrome differences and relative signs per axis. The test then removes that axis and tries the next one. There is no node limit. As a control it finds a 24-clique and checks all 21 compressions anew in graph coordinates over Gaussian integers.

The default run examines 1,124 hyperplanes over 59 graph representatives and retains 50 after isomorphisms. It visits 6,678,336 search nodes and finds no 25-clique. This computer-assisted argument does not assume the code has an eigenbasis for a larger Pauli group. It gives no exclusion for a group of rank five or less. It is not formalized in Lean.

The independent **./check full** run considers all 7,493 hyperplanes, retains 448 after isomorphisms, and visits 331,581,114 nodes. It gives the same negative answer without relying on the two-site certificate. The two output files are **results.txt** and **full.txt**.
