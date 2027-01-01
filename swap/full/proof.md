# A pair symmetry limits the product group to at most 16 elements

Suppose a seven-qubit distance-two code of rank 25 has a nonscalar preserving gate on a particular pair. Its local product group modulo local phases is elementary abelian of rank at most **four**. The proof below is computer-assisted and has not been checked in Lean. It leaves open the existence of codes with this property and smaller groups.

We use the [pair reduction](../multiple.md). In suitable local bases the code is the sum of a singlet tensored with the canonical optimal five-qubit projector $Q$ and a triplet sector of rank 19. The single-site Pauli compressions vanish. The product group injects into the order-32 Pauli group $G$ preserving $Q$, so it suffices to rule out equality.

## Working coordinates

Assume equality. Label $G$ by five bits, taking the five independent generators selected in **data.py** from the support of $Q$. Use commuting Pauli lifts with their actual signs. Products of the chosen generators give exact representatives $g_j$, $j\in\mathbb F_2^5$. The common eigenspaces have dimension one by character orthogonality and the zero trace of every nonidentity representative. Index them by $s$, with eigenvalues $(-1)^{s\cdot j}$. Calculate the set $S$ on which $Q$ is one by applying these characters to its Pauli expansion. Write $q_s=1_S(s)$.

Let $o(E)$ be the five-bit vector of commutation signs of a Pauli $E$ on the last five sites against the generators. Its action on the eigenbasis shifts $s$ by $o(E)$. The five physical X errors give a basis of shifts. Choose $|s\rangle$ by applying their product at mask $v(s)$ to $|0\rangle$, where $v$ is the inverse basis map. Thus the phase of E on this vector relative to the phase at zero is $\epsilon_E(s)$, identically one for X, and $(-1)^{v(s)_i}$ for Y and Z at site $i$.

Let $|0_{\rm pair}\rangle$ be the singlet. Label the other three vectors by $a=1,2,3$, applying the corresponding Pauli on the first qubit. The paired factors of each symmetry are the same rotation projectively. Choose their phases to fix the singlet. All rotations are commuting involutions or identities and can be diagonalized in orthogonal axes. Their triplet representation acts by the three characters $p_a$, with $p_1+p_2+p_3=0$ by determinant one. If $p_1=0$, we may freely rotate the last two axes together. All additions of labels below use exclusive-or.

In sector $s$, the singlet contributes $q_s$ dimensions. On the triplet use the three coordinates
$$
 |a_{\rm pair}\rangle\otimes|s+p_a\rangle.
$$
The triplet subspace $T_s$ has projection $R_s$ and dimension $r_s$, with $\sum_s r_s=19$. Coordinate $a$ is forbidden if $s+p_a\in S$, by detection between the singlet and triplet sectors.

For each residual single Pauli $E$ we have
$$
 T_{s+o(E)}\perp D_E T_s,\qquad D_E=\mathrm{diag}(\epsilon_E(p_a)).
$$
The common phase at sector $s$ drops out. For a Pauli on the first qubit its triplet block is, up to scalar, $K_a$, which kills axis $a$ and rotates the other two coordinates by a quarter turn. It follows that
$$
 T_{s+p_a}\perp K_a T_s.
$$
Both statements include zero shifts when applicable.

The three shifts may be sorted, by a simultaneous rotation with sign changes. This leaves 187 triples. An optional further reduction uses the 120 invertible linear maps $m$ on the five-bit space found in **data.py** preserving the five site triples $o(X_i),o(Y_i),o(Z_i)$ up to permutation and carrying $S$ to a translate. Such a map is realized by a site permutation and Clifford rotations on the residual sites. Indeed match the three single-site errors at each site by their shifts. The commutation signs determine the Pauli labels of the transformed generators uniquely, giving the inverse transpose action on $G$. Extra signs in the lifts act by a translation of the characters. Any required compensating translation is realized by X products. This keeps $Q$ fixed and acts linearly on the shifts $p_a$. The default computation keeps 11 triples.

## Integer dimensions

For a residual site the four operators including the identity map the code to orthogonal subspaces. On the triplet they give
$$
 \sum_{t\in L}r_t\le 3
$$
on every coset $L$ of the four shifts of that site. The analogous restriction from one of the first two qubits, keeping the singlet too, gives
$$
 (r_s+q_s)+\sum_{a=1}^3(r_{s+p_a}+q_{s+p_a})\le4.
$$
Count repeated shifts with multiplicities. These are exactly the six families of bounds used in **Search**. On the last family divide by the common multiplicity. The program selects all sites of rank at least two and their ranks, and assigns zero to sites forced empty. Treat the other sites tentatively as ones. If a line exceeds its bound by one it must contain a zero. If the excess is two it must contain at least two zeros, encoded by deleting each eligible position in turn and requiring a zero among those left. Larger excess would stop the computation. **fill0** branches on the first zero of each uncovered requirement, then chooses any further zeros to reach the target. This loses no assignment.

For $j\ne0$ let $b_j$ be the Walsh transform of $q+r$. Up to sign, this is the trace of the corresponding preserving Pauli against the code projector. Its weight $w_j$ equals the weight of $g_j$ plus two if the paired rotation is nontrivial. In particular $w_j\ge3$. The [support-three split](../../three/proof.md) forces $|b_j|=1$ for $w_j=3$. Also
$$
 2\sum_{w_j=3} b_j^2+\sum_{w_j=4,5} b_j^2\le125.
$$
Indeed for a pure code put $a_e=\mathrm{Tr}(P\sigma_e)$. Summing $\mathrm{Tr}(P E P E)=0$ over the 21 errors gives $\sum_e(21-4|e|)a_e^2=0$. We have $\sum_e a_e^2=128\cdot25$, $a_0=25$, and $\sum_e(-1)^{|e|}a_e^2\ge0$ by overlap with spin reversal. Subtracting the last sum twice from five times the first norm sum and adding the zero sum gives the bound after discarding all unselected nonnegative terms and dividing by eight. The test reports a surviving rank-three sector as unresolved if encountered. None remains.

## Supports of rays

For rank one represent $T_s$ by a unit ray $z_s$. For rank two use the unit normal to $T_s$. Enumerate its support $A_s$ as a nonempty subset of the three axes. For rank two with support of size one the plane uses the complementary axes. With larger support the plane meets all coordinates in the sense of nonzero coordinate projections. For $p_a=0$, a rank-two plane has to contain axis $a$ since $K_a$ must map it into its one-dimensional orthogonal complement. If $p_1=0$, a common rotation in the other two axes can make the two transverse entries of every ray with nonzero transverse projection both nonzero. This avoids a finite set of angles.

The program imposes the following pairwise rules on nonempty sectors.

* Across a residual edge two rank-one supports cannot meet in one coordinate. For ranks one and two the supports agree, since the transported ray is the normal. Two rank-two planes cannot be orthogonal.
* Across a paired edge with axis $a$, first take the support of $K_a z$ for a rank-one endpoint, by dropping $a$ and interchanging the other two axes. For ranks one and one the resulting support cannot meet the other support in one coordinate. For ranks one and two it must be empty or equal the normal support. For two planes both contain $a$, and the normal supports agree. In fact the image under the skew matrix of a plane containing $a$ is spanned by the conjugated normal.

Propagating deletions of incompatible masks and then branching on all remaining masks is exhaustive. If an axis never occurs together with another in a support, every $R_s$ splits off that axis. The Pauli product on the paired sites along this axis, diagonal in the chosen basis, would preserve the code. This contradicts the [two-site parity exclusion](../../parity/proof.md).

Whenever a residual bound is saturated, the four transported projections sum to the identity. Each diagonal sum has integral value one, so exactly one strictly fractional summand is impossible. Each off-diagonal sum vanishes, so it cannot have exactly one nonzero summand. These facts depend only on the masks.

## Phase and diagonal tests

For each ordered choice of the two axes $b,c$ complementary to $a$, fix one order. Where both entries are nonzero set $\rho_s=(z_{s,b}/z_{s,c})/|z_{s,b}/z_{s,c}|$. Use two symbols for $\rho_s$ and its conjugate.

* On a residual edge $s,t$ put $d=\epsilon_E(p_b)\epsilon_E(p_c)$. For two rank-one sectors with common support exactly $b,c$, orthogonality gives $\rho_t=-d\rho_s$. For ranks one and two the normal relation gives $\rho_t=d\rho_s$.
* On an edge from $K_a$ the phase is conjugated. Two lines satisfy $\overline{z_{s,b}}z_{t,c}=\overline{z_{s,c}}z_{t,b}$. Two planes have conjugate normals projectively. Thus $\rho_t=\overline{\rho_s}$ in both cases. For a line and a plane the normal is proportional to the rotated line, with ratio minus the reciprocal. This gives $\rho_t=-\overline{\rho_s}$.

The signed graph in **phaseTest** rejects only a path forcing a nonzero symbol to equal its negative. Ignoring other relations is a relaxation.

In **System** introduce $x_{s,a}=|z_{s,a}|^2>0$ for the selected entries, with sum one on each ray. The diagonal $y_{s,a}=(R_s)_{aa}$ is $x_{s,a}$ for rank one and $1-x_{s,a}$ for rank two, treating missing $x$ entries as zero. Empty sectors have zero diagonal. At saturation of the residual bound, $\sum_{s\in L} y_{s,a}=1$ for each axis. At saturation of the paired bound the singlet diagonal gives
$$
 q_s+\sum_{a=1}^3y_{s+p_a,a}=1.
$$
The system uses integer row elimination with gcd reduction and a size guard. An inconsistent equation discards the assignment. Finally for each positive coordinate try the augmented row $x_{s,a}=0$ without inserting it. If the entire row including its right side reduces to zero, this coordinate is forced to vanish, which discards the support.

## Reproduction

In this directory, run the following with Python 3.10 or later and GCC.

```sh
g++ -std=c++17 -O3 -o check check.cpp
python3 -I -B data.py | ./check
python3 -I -B data.py --all | ./check
```

The last command dispenses with all equivalences except permutation of the three axes. The shorter computation enumerates 7,883,093 dimension assignments passing the line conditions. The trace tests retain 3,629,953 of these. The initial support propagation retains 339,059. No assignment passes all tests. Outputs in this directory record the counts.

As a separate positive control, run `python3 -I -B control.py`. For each residual site it constructs a direct rank-24 example in the same basis by correlating the four Bell labels with the four translates of the optimal five-site code at that site. It checks the 21 Pauli conditions and the corresponding trace budget at rank 24. The control tests the coordinate model independently of the rank-25 enumeration.
