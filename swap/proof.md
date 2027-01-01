# A restriction on a two-site swap

Consider a rank-25 seven-qubit distance-two code commuting with the swap of two sites in some local bases. [The two-site commutant argument, Physics Commons 13116](https://github.com/OpenRSI-Foundation/physics-commons/issues/13116) establishes purity and shows that the singlet sector must have rank $k=4,5$ or 6. Here the first two values are excluded by integer certificates. The case $k=6$ remains possible under this test.

## Triplet reduction

Use the basis $|s\rangle$ (the singlet) followed by $i(\sigma_j\otimes I)|s\rangle$ for the three triplet coordinates. Let $Q$ be the resulting five-site singlet-sector projection of rank $k$. Let $P$ be the triplet-sector projection of rank $d=25-k$ acting on $\mathbb C^3\otimes\mathbb C^{32}$. Each projection has zero compression of the fifteen single-qubit Paulis on the last five sites. For $P$ this also holds for each Hermitian generator $K_{ab}=i(e_{ab}-e_{ba})$ on the triplet. This follows by compressing the collective operators $(\sigma_j\otimes I+I\otimes\sigma_j)/2$, which act on the triplet by the Pauli commutator. The off-diagonal single-qubit compression equations give $(I_3\otimes Q)P=0$.

Write $\Gamma$ for transposition in the triplet only and decompose
$$
 T=\operatorname{Tr}_{3} P,\qquad
 A=(P-P^\Gamma)/2,\qquad S=(P+P^\Gamma)/2-I_3\otimes T/3 .
$$
The partial trace here is unnormalized. Suppress identity factors. For the rest of the proof $\tau$ denotes trace on the five qubits times normalized trace on the triplet. Thus $P=T/3+S+A$ is a sum of orthogonal components, and the coefficient of any five-site Pauli in $S$ or $A$ is respectively real symmetric traceless or imaginary skew. In particular $T_1=Q_1=A_0=0$ by detection.

Put $H=I-Q-T$. Besides $Q,P$, the following operators are positive:
$$
 W=\sum_{a<b}K_{ab} P K_{ab} = T-P^\Gamma,\qquad
 H,\qquad H-2A,\qquad I-4E_i(P),\qquad I-4E_i(Q).
$$
To see both statements about $H$, start with the full code projection
$B=|s\rangle\langle s|\otimes Q+P$. For either of the two special qubits, the identity minus the sum of all four Pauli translates of $B$ is positive by purity. Average these two complements. In the displayed basis the three left and right Pauli matrices each have the same triplet block $K_{ab}$ up to signs, and mutually opposite singlet-to-triplet entries of modulus one in the corresponding coordinate. Thus the average is block diagonal, with singlet block $I-Q-T$ and triplet block $I-P-Q-W=H-2A$. The last two erasure complements again follow from orthogonal translates.

## Equalities

Use $\tau(Q)=k,\ \tau(T)=d,\ \tau(Q^2)=k,\ \tau(QT)=0$. Taking traces of $P^2=P$ and $PW=0$ gives
$$
  \tau(T^2)/3+3\tau(S^2)+3\tau(A^2)=d,\qquad \tau(T^2)+6\tau(A^2)=d.
$$
Finally $\sum_w(15-4w)\tau(Q_w^2)=0$ and the analogous weighted sum for $P$ vanishes. These are precisely the six nontrivial equality rows, in addition to the prescribed constant shells.

## Exact tests

The file **verify.py** shares the spatial filters, coefficient counts and integer pivots in the [parity calculation](../parity/proof.md). Here the five labels are $I,Q,T,S,A$ in that order. For each center take Gram rows made from the entire selected auxiliary coefficient of each Pauli word, filtered by its weight and the spatial row mask. The trace in the real Gram is $\tau$. The variables used in **add** are the real contributions to $\tau(U_u V_v W_w)$ restricted to a given number of sites with three distinct active Pauli letters. Their values are invariant under permutations of the three component-weight pairs by trace cyclicity and conjugation. Terms with a single nonscalar triplet factor or with just one skew and one symmetric traceless factor vanish by orthogonality. The parity of the number of skew coefficients must equal the parity of the number of all-distinct sites. Otherwise the product trace is purely imaginary.

For $k=5$ one more family uses the center $I-4E_i(P)$. In each row replace a triplet coefficient $X$ of type $S$ or $A$ by the vector
$$
      v(X,L)_i=\sum_{j,k}\epsilon_{ijk}(XL)_{jk}.
$$
Sum the vector-row Grams over the six real symmetric matrices $L=e_{aa}-e_{bb}$ of weight 2 and $L=e_{ab}+e_{ba}$ of weight 3, for the three unordered pairs $a<b$. For each type of $X,Y,Z$ the relation
$$
   \sum_L w_L v(X,L)^* Y v(Z,L)
      = c_{XYZ}\operatorname{Tr}(X^* Y Z)
$$
is verified in **factors** by direct integer arithmetic on spanning matrices. The real skew basis can be used because the identity extends by conjugate linearity in $X$ and linearity in $Y,Z$. The same trace normalization factor is understood on both sides.

All five coefficient families have sums of squared normalized Hilbert–Schmidt norms at most 1. For $T$ this follows from $0\le T\le I-Q$. For $S,A$ use orthogonal component projection of $P$. The normalized triplet trace of a product of three coefficients is bounded by $\sqrt{3}$ times the product of their normalized Hilbert–Schmidt norms. Consequently the same absolute bound 32,768 per variable remains conservative. The dual contractions plus this error bound are strictly negative for both $k=4$ and $k=5$.
