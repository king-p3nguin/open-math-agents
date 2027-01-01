# Five qubits, six dimensions and a gap for two orthogonal codes

These are auxiliary results for the seven-qubit problem. The arguments combine ordinary finite-dimensional mathematics with three exact Python checks. They have not been verified in Lean. All array indices in the checks start at zero.

**Proposition.** Every binary $((5,6,2))$ code projector is conjugate under a tensor product of five single-qubit unitaries to the projector $Q_0$ below. If $Q,Q'$ are two such projectors with $QQ'=0$, put $s=\operatorname{Tr}(Q\theta Q')$, where $\theta A=Y^{\otimes 5}A^t Y^{\otimes 5}$. Then
$$
                        (s-2)(s-3)\geq 0.
$$

Here and below a code detects every one-site Pauli. Its compression may at first be any scalar. Traces on the full Hilbert space are unnormalized.

## The individual code

Write $X=16Q=\sum_p x_p\sigma_p$ in the usual Hermitian Pauli basis. Denote the projection onto the Pauli terms with a blank at $i$ by $E_i$. Theorem 2 and the equality discussion at the start of Theorem 3 of [Rains, Quantum codes of minimum distance two](https://arxiv.org/abs/quant-ph/9704043) imply
$$
 x_0=3,\quad x_p=0\quad(1\le |p|\le3),\quad
 \sum_{|p|=4}x_p^2=15,\quad \sum_{|p|=5}x_p^2=24,\quad Q\theta Q=0.
$$
In particular the code is pure. The four copies of its range under the identity and the three Paulis at one site are mutually orthogonal, so $4E_i(Q)$ is the projection onto their sum. Thus $E_i(X)X=4X$.

Write $X_i$ for the weight-four part missing site $i$. The complementary projection $I-4E_i(Q)=(I-X_i)/4$ is identity on the omitted site tensored with a rank-four projector on the other four qubits. The latter detects each one-site Pauli with zero compression. Indeed its nonconstant part has only weight four, so averaging it over the four Paulis on any one of the four sites gives $I/4$. The four translated projections sum to identity. By Rains, Theorem 8, it is locally equivalent to the standard four-qubit code. Consequently in suitable oriented local frames on its four occupied sites, $X_i$ is the negative sum of the three words $XXXX, YYYY, ZZZZ$. The five choices of frames may initially be unrelated.

### Four-copy calculation

The first verifier, **rigidity.py**, uses only integer arithmetic, Gaussian integers and rational linear algebra. Here is the definition and derivation of its rows.

Use four slots at each of the five sites. Label tensors $B_j(a,b,c,d)$ by $j=0,\ldots,13$, with the local Pauli alphabet $0,1,2,3=I,X,Y,Z$.
* Label 0 means all four slots blank.
* Labels 1 through 6 are the six pairs in lexicographic order. The selected two slots carry the same active label and the other two are blank.
* Label $7+i$ means slot $i$ blank, with the alternating tensor of the three active labels on the other slots in their original order.
* Labels 11, 12, 13 mean all active with the two equalities in the respective pairings $12|34,13|24,14|23$, written here with one-based slots. These three indicator functions overlap when all four entries agree.

For a five-tuple of labels take the sum of the products of four Pauli coefficients times the product of the five tensors. Average over all site permutations. Also average over replacing $Q$ by $\theta Q$, which kills odd total weight and preserves all the hypotheses. Call the result $T$. Reordering the four copies gives the signed identifications in the verifier. The tensors are invariant under independent proper rotations at each site. Each has an input tuple on which only that tensor is nonzero and its value is 1. Every local expansion used in the verifier is checked on all 256 tuples. No spanning theorem for invariant tensors is required.

There are 41 variables. Start from the operator identities
$$
            X^2=16X,\quad X\theta X=0,\quad
            X\sigma_e X=0\ (|e|=1),\quad E_i(X)X=4X.
$$
Take the normalized trace against a Pauli $b$, multiply by two more coefficients $x_c x_d$, and contract the four indices $(e,b,c,d)$ against the local tensors, with $e=0$ in the first, second and last identities. In the product side, the substitution for a local tensor is
$$
  (p,q,c,d)\longmapsto \sum_{e,b}\tfrac12
     \operatorname{Tr}(\sigma_p\sigma_e\sigma_q\sigma_b) B_j(e,b,c,d).
$$
Spin reversal inserts a minus sign for active $q$, and erasure requires $p=0$ at the selected site. Homogenize a lower-degree side with $x_0=3$ and keep the real part. If one site is entirely blank in all four slots, evaluate the contraction directly in the four-qubit frames just described. These 1,239 equalities have rank 37. With $T_{00000}=81$, three parameters remain.

Five more rows are squared norms of quadratic covariants, averaged as above. The local maps on two Pauli indices are the two scalars (both blank, or both equal and active), the three vector maps (first active only, second active only, or their cross product), and the symmetric traceless part when both are active. For the last map its Gram kernel is six times the orthogonal projection to symmetric traceless tensors. The verifier lists the tensor products and the two linear combinations used in the squared norms.

For the last positive row, reorder $X^{\otimes 4}$ by sites. On each of the first four sites take one of the two real four-qubit vectors which are products of unnormalized singlets on $12|34$ or $13|24$. On the last site use one of three vectors indexed by $i=0,1,2$. At bit string $b$ its value is $b_i-b_3$ if the Hamming weight is $h+1$, zero otherwise. Use the lexicographically ordered $2^4\cdot3$ choices to form $\psi_h$ with coefficients $(-1,-1,1,1,1,-1)$ at indices $3,4,5,6,7,8$ and zero elsewhere. The row is the sum of $\langle\psi_h,X^{\otimes4}\psi_h\rangle$ with positive weights $2,1,2$ for $h=0,1,2$. Positivity follows from $X\ge0$.

The verifier finds one point where all six rows vanish, with the required normalization, and checks it in every equality. In its basis of differences $(a,b,c)$, the six inequalities have normals, up to positive scaling,
$$
 \pm(0,2,-1),\quad \pm(-2,-12,7),\quad (0,3,-2),\quad (8,-7,2).
$$
Thus $c=2b,\ a=b,\ -b\ge0,\ 5b\ge0$. This proves uniqueness of the moments. Three values suffice here:
$$
 T_{1,6,11,12,12}=0,\qquad T_{6,11,12,12,12}=0,\qquad
 T_{6,11,11,12,12}=8.
$$

### Recovering the frames and the code

In the first contraction, slots one and two use the same missing site $i$, slots three and four a different missing site $j$. The shared-site tensor 11 and the two single-pair tensors identify the two row indices within each of $X_i,X_j$. The result is the average over choices of the two crossed sites $u,v$ of
$$
       \sum_{a,b=1}^3 |\langle f_{ia}^{u},f_{jb}^{u}\rangle|^2
                       |\langle f_{ia}^{v},f_{jb}^{v}\rangle|^2 ,
$$
where $f_{ia}^u$ is the axis at site $u$ of row $a$ in $X_i$. Every summand vanishes. The three orthogonal change-of-frame matrices on the common sites have disjoint supports. Each has at least three nonzero entries out of nine, hence each is a signed permutation. All frames at a given site therefore use the same three axes up to sign and order. Each pair of rows at distinct missing sites agrees on exactly one common axis, signs ignored.

Label the axes by the field with three elements. Reorder the axes at sites $j>0$ to make the rows of $X_0$ constant. Name the rows in all other $X_i$ by their axis at site 0. For fixed $i>0$, the three remaining column permutations have disjoint graphs by comparison with $X_0$. They have the form $a\mapsto e_i a+t_{ij}$ with a common slope, since distinct slopes would meet. For rows with equal label at site 0, no other common column agrees. This forces all $e_i$ to coincide. Choose the labels at site 0 to make the slope 1. The two common offsets of any two rows of the four-by-four off-diagonal table must have differences 1 and 2 in some order. The verifier **combinatorics.py** enumerates the $6^4$ tables and finds six possibilities, related by applying one permutation $t\mapsto u t+v$ to every entry. This is induced by relabeling the axes at the positive sites by $a\mapsto ua+v$ and those at site 0 by $a\mapsto ua$. All axis permutations can be implemented by proper rotations with signs. It follows that the 15 unsigned weight-four words are the cyclic shifts of $IZYYZ, IXZZX, IYXXY$, a set verified to have the required properties.

In the second contraction the first two slots select the same row of $X_i$ through the 11 site. The other two slots select the same weight-five word. We obtain a sum of squares of coefficients of words that match the selected row on three specified active sites. None can occur. In the third contraction the match is on two sites. Fix a nonzero weight-five word and a missing site $i$. Each of the four other axes determines one of the three rows of $X_i$, and no row occurs three times. At most two of the six pairs give a match. Since the coefficients squared sum to 24, the average bound is $24\cdot2/6=8$. Equality forces row counts $2,2,0$ in some order for every such word and every $i$. Hence the weight-five words commute with all 15 weight-four words.

The 15 labels together with zero form a four-dimensional binary vector space $G$ of commuting projective Paulis. Lift a basis to commuting Hermitian involutions and use their products as representatives. The 16 characters have eigenspaces of dimension two by trace orthogonality. Their centralizer in Pauli labels is the disjoint union of $G$ and $h^{\otimes5}G$ for the three axes $h$. All these finite statements are checked directly.

The projection $Q+\theta Q=(3I+\sum_i X_i)/8$ selects six characters $D$. Its nontrivial Walsh sums on $D$ have magnitude 2. Their restrictions to the four-element subgroup of words blank at $i$ have character multiplicities $0,2,2,2$ because $(3I+X_i)/4$ is a projection. On each eigenspace the three global axes act as a traceless Pauli basis. The weight-five part of $X$ is zero off $D$. For each global axis $h$, its six amplitudes on $D$ have Walsh transform zero at every $g$ with $|h^{\otimes5}g|=3$. The checker lists all 48 choices of $D$ and computes these three nullities by rational elimination. Exactly one is 1 and the other two are 0. For each possible surviving axis there are 16 choices related by translation. These translations are realized by Pauli conjugation, by nondegeneracy of the Pauli commutation pairing. Simultaneous cyclic permutation of the three axes preserves the label group and permutes the three possibilities transitively. The surviving line has fixed norm, and either sign is attainable by conjugation with a different global axis.

This proves the classification. A representative, checked by multiplication and single-site sandwiches, is
$$
 16 Q_0=3I+\operatorname{cyc}(IZYYZ+IXZZX-IYXXY+2ZXYYX)-2ZZZZZ.
$$
Here each cyclic sum has five terms. This is the five-qubit nonadditive code of [Rains, Hardin, Shor and Sloane](https://arxiv.org/abs/quant-ph/9703002).

## An exact inequality for the pair

The verifier **overlap.py** checks a polynomial certificate in **identity.json**. By the classification and invariance of the trace and spin reversal we may take $Q=Q_0$ and $Q'=UQU^\dagger$ with $U$ a tensor product of determinant-one single-qubit unitaries. At each site use four real coordinates $q_{j,a}$ in the basis $e=(I,-iX,-iY,-iZ)$. Thus $U=\sum_u m_u e_u$, where $m_u=\prod_jq_{j,u_j}$. Put
$$
 N=\prod_j \sum_a q_{j,a}^2,\quad
 C=8\operatorname{Tr}(Q U(\theta Q) U^\dagger),\quad
 L_v=8\operatorname{Re}\operatorname{Tr}(Q U Q e_v^\dagger).
$$
For the unit quaternions in question, $N=1,\ C=8s$, and orthogonality gives $Q U Q=0$, so all $L_v=0$.

Use the finite group of signed coordinate permutations generated in the verifier. Five generators are left multiplication by product Paulis in the $e$ basis that commute with $Q$. Two more are simultaneous site permutations and conjugations of the local factors by single-qubit rotations. Each local axis map is checked to be proper, and the total transformation preserves $Q$. The last generator sends $U$ to $U^\dagger$. They preserve $N,C$ and preserve the condition $Q U Q=0$. For the adjoint generator use spin reversal, cyclicity of trace, and $\theta U=U^\dagger$. Denote group average by brackets.

For a pair of local letters in nondecreasing order use the lexicographic indices 0 through 9. Thus $M_{00777}$, for example, would mean the product of the corresponding five degree-two monomials. Take
$$
 f=M_{00077}+M_{00099}+M_{00474}-M_{00490}+2 M_{20211},
 \qquad g=M_{21160}.
$$
Let $F$ and $G'$ be the sums of their 32 left translates by the five commuting projective Pauli generators, each with the sign given by commutation of the translating word with $IIIIX$. Translation in this formula uses the real coordinates of $e_a U$, with the coefficient originally at letter $b$ sent to $a\oplus b$ with its quaternion multiplication sign. Evaluating a translated polynomial on the basis symbols instead of their duals has the same effect because the inverse differs only by a sign, and each site has even degree.

The exact identity checked is
$$
 d (C-16N)(C-24N)
 = 768d\left\langle F^2+112(G')^2\right\rangle
     +\sum_{r=1}^{225} a_r\left\langle M_{t_r}^{(3)} L_{v_r}\right\rangle.
$$
The file contains a positive integer $d$ followed by the triples $(a_r,t_r,v_r)$. Each entry of $t_r$ indexes the lexicographically ordered triples of letters with repetition allowed. The verifier expands the traces by Pauli multiplication, forms the difference between the sides before averaging, and visits every signed monomial orbit meeting the difference. An orbit with a negative stabilizing sign averages to zero. On every other orbit it checks that the signed sum of coefficients is zero. It visits 443,778 monomials in 229 orbits and uses no numerical linear algebra.

The last sum vanishes on an orthogonal pair. Dividing by $64d$ proves the asserted gap. This argument does not assert that the overlap is an integer.
