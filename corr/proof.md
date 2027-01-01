# Ranks after postselecting any pair of sites

Suppose that a seven-qubit distance-two code has dimension 25. Write $V$ for an isometric encoder from 25 dimensions. For a unit vector $z$ on two sites let $V_z=(\langle z|\otimes I)V$. Its rank is independent of the chosen encoder.

* **Every nonmaximally entangled outcome has rank at least 12**, including every product outcome. This applies to biased codes and does not require any symmetry.
* Put $z\propto |00\rangle+t|11\rangle$, $0\le t<1$, by choosing local bases. Write $p,q$ for the probabilities of 0 at the first and second sites. The rank is 25 if $p+q>1$, and at least 18 if $p+q<1$. In particular if the rank is below 18 then $p+q=1$, and both chosen bases diagonalize the single-site marginals.
* Each eigenspace of a two-site product Pauli intersects the code in dimension at most 13. This is an intersection bound without requiring that the Pauli preserve the code.
* **Every maximally entangled outcome has rank at least 6**, by the [first exclusion](impure.md) and the [arbitrary-bias test](general.md). For pure codes there is also a [shorter rank-five exclusion](bell.md). The other assertions have analytic proofs.

Here pure means zero compression of all weight-one Pauli operators. These are necessary conditions. They do not show whether such a code exists. The argument for the intersection bound extends the weight calculation in [Chucheng Xiang, Lemma 7.1](https://hexagonmath.org/pdf/2612.03946v3) beyond the symmetry assumption. We use the odd-length shadow calculation of [Rains](https://arxiv.org/abs/quant-ph/9704043).

## An odd-length trace estimate

For a matrix $U$ on five qubits put $U_w$ for its component of Pauli weight $w$, $\theta U=Y^{\otimes5}U^\mathsf{T}Y^{\otimes5}$, and $f(U)=\sum_E\operatorname{Tr}(U^* E U E)$ over the 15 weight-one Paulis. Use the unnormalized Hilbert–Schmidt inner product. Since the eigenvalues of this conjugation sum are $15-4w$,
$$
 f(U)=-3\|U\|^2+2\langle U,\theta U\rangle
       +16(\|U_0\|^2+\|U_1\|^2)+8(\|U_2\|^2+\|U_3\|^2).
$$
A five-qubit detection code with projector $Q$ of rank $s>0$ and compression scalars $c_E$ thus satisfies
$$
 s\sum_E c_E^2=f(Q)\ge -3s+\frac{s^2}{2}(1+\sum_E c_E^2).
$$
Here $\theta Q$ is positive and the scalar and first shells follow from the traces. This implies $s\le6$. Also, no site of the seven-qubit code can be fixed in a pure state. Indeed, remove that site. Cutting at any site with full-rank density would give two orthogonal 25-dimensional images in dimension 32. If every site were fixed the rank would be one.

## Unrestricted parity intersections

Choose local bases and let $r$ be the dimension of the subcode supported on $00,11$ at the selected sites. Assume $r\ge14$. Its encoder has components $\sqrt{p}F,\sqrt{1-p}G$, with $F,G$ isometries into 32 dimensions and $0<p<1$. Both chosen marginals are diagonal and both probabilities of 0 equal $p$. Write $A,B,C,D$ for the four slices of the **full** encoder in order $00,01,10,11$. Then
$$
 B^* B=C^* C=pI-A^*A .
$$
Their common kernel is precisely the domain of the parity subcode, so each has rank $25-r$. Detection of the two off-diagonal matrix units and their adjoints, evaluated between this subcode and the whole code, gives
$F^*B=F^*C=G^*B=G^*C=0$.
It follows that $\dim(\operatorname{ran}F+\operatorname{ran}G)\le r+7$. This argument uses neither invariance nor an opposite parity subcode.

Write $u=1-p$, $b=p-u$, $L=FF^*$, $M=GG^*$, $N=FG^*$, $d=\operatorname{Tr}(LM)\ge r-7$, and $R=\sum_E c_E^2$ on the last five sites. Taking the squared norm of $p F^*E F+u G^*E G=c_E I_r$ and summing gives
$$
 rR=p^2 f(L)+u^2 f(M)+2pu f(N).
$$
For the spin term, $\langle N,\theta N\rangle\ge-\operatorname{Tr}(L\theta M)$. Indeed set $J=Y^{\otimes5}$, $X=F^*J\overline G$. Direct substitution using $\overline J=-J$ gives $\langle N,\theta N\rangle=-\operatorname{Tr}(X\overline X)$, bounded below by $-\|X\|^2$. Consequently the three combined spin inner products are at least
$$
 \langle pL-uM,\theta(pL-uM)\rangle\ge-\|pL-uM\|^2 .
$$
The first shells give $p^2\|L_1\|^2+u^2\|M_1\|^2\ge\|(pL+uM)_1\|^2/2=r^2 R/64$. Keeping the scalar shells of $L,M$ yields
$$
 (r-r^2/4)R
 \ \ge\ -4r+d+r^2/4+b^2(r^2/4-r-d)
 \ \ge\ (r-14)(r+2)/4+b^2(r^2/4-2r).
$$
The second inequality uses $r-7\le d\le r$. Hence $r=14$, $b=R=0$, and equality holds throughout. In particular $N_0=0$ and the shells of weights 1, 2, 3 of all three matrices vanish.

Identifying the pair with an auxiliary qubit gives the six-site projector $\Omega=\tfrac12\left(\begin{smallmatrix}L&N\\N^*&M\end{smallmatrix}\right)$. For two distinct residual sites $j,k$, only constant shells survive tracing them out, so $\operatorname{Tr}_{jk}\Omega=(14/16)I_{16}$. Detection at $j$ with zero scalars makes $Q_j=I_{32}-2\operatorname{Tr}_j\Omega$ a rank-four projection. But $\operatorname{Tr}_k Q_j=I_{16}/4$ has rank 16, more than twice its original rank. This contradiction proves $r\le13$. Flipping one bit treats the other parity.

## Postselection in Schmidt bases

Keep the full slices $A,B,C,D$, now in the bases for the specified outcome $z$. Let $h=1-p-q$, $W=\ker(A+tD)$, $r=\dim W$. The compression equations give
$$
 A^*A+B^*B=pI,\quad A^*A+C^*C=qI,\quad D^*D-A^*A=hI,\quad
 A^*C+B^*D=\lambda I,\qquad A^*B+C^*D=\mu I .
$$
Thus on $W$,
$(1-t^2)(D|_W)^* D|_W=hI_W$.
If $h<0$ this forces $W=0$. If $h=0$, both $A,D$ vanish there, and the intersection bound applies. Any nonzero such $W$ makes the two marginals diagonal since a vector supported on the opposite parity already has diagonal marginals.

Suppose $h>0$. Write $J=D+tA$. The difference $J^*J-(A+tD)^*(A+tD)=(1-t^2)h I$ gives $\operatorname{rank}J=25$. Moreover $J^*J$ acts on $W$ by the positive scalar $(1-t^2)h$. Let $e$ be the inclusion of $W$. Substitution of $Ae=-tDe$ gives
$$
 (Be)^* J=(\lambda+t\overline\mu)e^*,\qquad
 (Ce)^* J=(\mu+t\overline\lambda)e^* .
$$
It follows by applying $J(J^*J)^{-1}J^*$ that the projections of $Be,Ce$ onto $\operatorname{ran}J$ are each scalar multiples of $Je$. Both $(Be)^*Be,(Ce)^*Ce$ are scalar, since $(Ae)^*Ae$ is scalar. The remaining two maps into $(\operatorname{ran}J)^\perp$ therefore each have scalar Gram, and their target has dimension seven. If $r>7$ the remaining maps vanish. But $Je=(1-t^2)De$ and all four slices would be multiples of a single scaled isometry. This factors the subcode into a fixed two-site vector and a five-site detection code of dimension $r>7$, contradicting the odd-length estimate. This proves $r\le7$.

## Maximally entangled outcomes for pure codes

A local change of bases puts the chosen outcome on the singlet. Its kernel inside the code then lies in the triplet. If the kernel had dimension at least 21, take a 21-dimensional subcode and let $P$ denote its projection. Use the [triplet calculation](../swap/proof.md) with **no singlet sector at all**, $Q=0$, $d=21$. The subcode itself detects all single errors with zero compression. The three equalities are the two traces for $P$ and the residual noise identity for $P$. The centers are $P,\ I-T,\ I-T-2A,\ T-P^\Gamma,\ I-4E_i(P)$ and the vector form of the last center. The same coefficient bound 32,768 applies.

Run `python3 -I -B verify.py` in this directory with the neighboring parity and swap directories present. The check reconstructs 108 Grams, verifies 606 strictly positive integer pivots and bounds the nonconstant remainder against an exact negative constant. This rules out dimension 21. It does not use a swap symmetry of the original code.

The [second certificate](bell.md) excludes rank five by working simultaneously with the 20-dimensional kernel and its five-dimensional complement.
