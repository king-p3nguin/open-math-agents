# Support-three involutions force a 13 + 12 split

Assume a seven-qubit code of dimension 25 and distance at least two is preserved by the tensor product of three traceless one-site Hermitian involutions, in arbitrary local bases. The dimensions of the two eigenspaces inside the code must be 13 and 12 in some order. The existence of a code with those dimensions is left open by this certificate.

## Reduction to two families of isometries

In local eigenbases the symmetry is the product of the first three Z operators. By [Qian and Yu, Theorem 2](https://github.com/OpenRSI-Foundation/physics-commons/issues/3922), the code is pure. Label the four even bit strings by the vertices of a tetrahedron. Label each odd string by the same vertex as its bitwise complement. The four probabilities of the strings in each sector are fixed at 1/4 for every unit code vector in that sector. Indeed the constant and the three signs of the bits form an orthogonal basis of functions on the sector, and each sign has expectation zero. By polarization the four encoder blocks in sector $s$ are $U^s_i/2$, with each $U^s_i$ an isometry from that sector into the space of the remaining four qubits. Thus neither sector can exceed dimension 16, including if the opposite sector were zero.

Use $+$ for the larger sector of dimension $d$, and $-$ for the other of dimension $25-d$. Write $X^s_{ij}=U^s_i(U^s_j)^*$. In addition to the matrix unit identities and the single-Pauli conditions we have
$$
 (U^+_i)^*U^-_j+(U^+_j)^*U^-_i=0 \quad (i\ne j).
$$
Each pair of distinct even strings differs in two bits. At the remaining bit, the off-diagonal matrix unit with the appropriate orientation pairs these two strings with the complements in reverse order. These are its only two nonzero entries from one sector to the other. Its compression vanishes.

## Cubic variables and equalities

Use the real part of the unnormalized trace of three shell matrices on four qubits. A shell is the sum of Pauli coefficients of the indicated weight times their Pauli words. Further separate contributions by the number $h$ of positions with three distinct nonidentity Pauli letters. The only local patterns that can contribute are all blank, two identical letters and a blank, or three different letters. The variable for three identity factors is the constant 16. The blank shell of $X^s_{ii}$ is $\dim(s)I/16$.

Average the scalar data over all vertex permutations and the phases $U^s_i\mapsto e^{s\mathrm i\phi_i}U^s_i$, which preserve the displayed conditions. A moment vanishes unless the signed incidences $s(e_i-e_j)$ sum to zero. Permuting the three factors by an odd permutation contributes a sign $(-1)^h$ from the Pauli trace. Taking adjoints of all three labels gives the same sign, by complex conjugation of the coefficients. These are the only symmetries used in **canon3**. Products of three coefficient arrays have absolute trace contribution at most 256 per variable. In fact the coefficient arrays have Euclidean norms at most one since each $X$ is a contraction. For each first Pauli word the other two are paired by a permutation, giving a bound of one by Cauchy–Schwarz. The first array has 256 entries, so its 1-norm is at most 16, and the trace contributes 16 more.

The first two kinds of equations in **traceeq** take the trace against one more shell after applying
$$
 X^s_{ia}X^s_{aj}=X^s_{ij},\qquad
 X^+_{ia}X^-_{bj}+X^+_{ib}X^-_{aj}=0\quad(a\ne b).
$$
The following three kinds use $\sum_a X^s_{ia} E X^s_{aj}=0$ for any one-site Pauli $E$ on the last four sites. Multiply on the left or right by $E$, sum over the twelve choices and divide by four. This gives factors $3-u$ or $3-v$ for the two shell weights. For the last kind take the trace with a third shell, restricting to words blank on the site of $E$, and average the left multiplication over the three axes there. Summing over sites gives the number of triple blanks minus one third the count of equal active pairs in the first two slots with the third blank. The last two rows for each sector use the summed one-site detection condition contracted against the whole sector projection and the squared norm of the weight-one part of $\sum_i X^s_{ii}$, which is zero.

## Positive matrices and exact verification

The three centers in the certificate are
$$
 P=[X^+_{ij}]_{ij},\qquad D=I-X^+_{00},\qquad
 R=I-[E_k(X^+_{ij})]_{ij}.
$$
The matrix $P/4$ is the sector projection. The conditional expectation $E_k$ keeps only words blank at residual site $k$. The last center is the complement of four orthogonal Pauli translates of $P/4$.

Take rows consisting of one label and shell in a single auxiliary coordinate, with its spatial letters filtered exactly as in the [two-site calculation](../parity/proof.md), now with four spatial sites. In **terms** the coefficient is the filtered pattern count divided by the number of words realizing that pattern on four sites. A real Gram uses the first label adjointed, the center, and the second label. The matrix $D$ has only one auxiliary coordinate. For $R$, the marked site must be blank in the central slot, so the trial rows have the same support status there. Taking sums over orbits or differences between two rows exchanged by a transposition is a further congruence. Only the positive direction of the Gram implication is used.

Run **python3 -I -B verify.py** from this folder. The script reconstructs the 271 linear equalities and 69 Gram matrices for each rank. It checks the 641 strictly positive integer pivots of each collection of dual matrices by fraction-free elimination. The equality combination plus the contracted Grams must be nonnegative. For every case the constant term plus 256 times the sum of absolute nonconstant coefficients is strictly negative, all in rational arithmetic. Thus $d=14,15,16$ are impossible. This is a computer-assisted proof. The certificates have not been formalized in Lean.
