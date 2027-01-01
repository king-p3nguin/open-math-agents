# Bounds on the two eigenspaces of a product Pauli

Suppose a **pure** rank-25 code detects one-site errors and is preserved by a product of traceless Hermitian involutions on $m$ sites. The other factors are identities. In local coordinates the involution is $G=Z^{\otimes m}\otimes I$. Write $P_s$ for the code projector in the sector with eigenvalue $(-1)^s$, with $d_s=\mathrm{Tr}\,P_s$ and $d_0\ge d_1$. A change of sign can always arrange this ordering.

* For $m=4,5$ the larger dimension is at most 14. Only $13+12$ and $14+11$ remain.
* For $m=7$ it is at most 21.

Here purity means zero compression for the 21 one-site Paulis. For $m=4$ it is automatic by [Qian and Yu, Theorem 2](https://github.com/OpenRSI-Foundation/physics-commons/issues/3922). For $m=5,7$ this proof makes no assertion about an impure code.

If $m<7$, use a site outside the support. The four Pauli translates of each code sector are mutually orthogonal inside its 64-dimensional physical sector. Thus $d_s\le16$. If $m=7$, the compression of $\sum_i Z_i$ vanishes. On the even sector this matrix has 22 positive eigenvalues (weights 0 and 2) and 42 negative ones, with multiplicity. The signs are reversed on the odd sector. Projection onto either sign subspace is injective on a zero-compression subspace, so $d_s\le22$.

The five certificates exclude $(m,d_0)=(4,15),(4,16),(5,15),(5,16),(7,22)$. They do not assume any symmetry within a sector. They are integer certificates outside Lean.

## Orbit coordinates

Pauli letters $0,1,2,3$ denote $I,X,Y,Z$, with multiplication of labels by exclusive or. For a word $p$ set
$$
 x_p^s=\mathrm{Tr}(P_s\sigma_p)/d_s .
$$
These coefficients are real and at most one in absolute value. For $p\oplus q\oplus r=0$ use the average of
$$
 D^{stu}_{pqr}=
 x_p^s x_q^t x_r^u\ \mathrm{Re}\,\mathrm{Tr}(\sigma_p\sigma_q\sigma_r)/128
$$
over the two sets of site permutations and independent permutations of Pauli axes fixing the label of $G$ at each site. This is averaging the observable of a fixed code. No invariance of the code under the averaging group is required. Equivalently one may conjugate the code by local unitaries implementing axis permutations with appropriate signs. The product of the three required coefficient signs cancels the change of trace phase, and local signs can always be chosen to preserve $Z$ on the active sites.

There are ten local types on the support, recorded by replacing $I,Z,\{X,Y\}$ by $0,1,2$. There are five types off it, recorded by replacing every nonidentity by 1. The multisets $a,b$ of local types specify an orbit. **corners** gives the three word profiles $(z,t,h)$ counting active $Z$, active $X,Y$, and nonidentity outside. Oddly many sites with three distinct nonidentity letters give zero. Each word must commute with $G$, so its active transverse count must be even. If it or its product with $G$ has weight one, its coefficient vanishes by purity.

Permuting the three slots preserves the real part. Multiplying the words in any two slots by $G$ changes the moment by the product of their sector signs. Indeed the two phase factors from choosing Hermitian representatives occur twice, and $G$ commutes with the words. A coefficient at $I$ is 1, and at $G$ it is $(-1)^s$. **var** applies these rules, using the canonical representative of each orbit. The identity-only moments give the constant. For every remaining averaged coordinate the absolute bound 1 suffices.

## The equalities

Sum $D^{stu}_{pqr}$ over all $p,q,r$ with a fixed profile for $r$ and zero exclusive or. From $P_sP_t=\delta_{st}P_s$ the sum times $d_t$ equals 128 times the sum of the same moments with $q=0$ when $s=t$, and zero otherwise. This follows by substituting $P_s=(d_s/128)\sum_p x_p^s\sigma_p$ and multiplying the equation against $x_r^u\sigma_r$.

At any marked site and for any one-site Pauli $L\ne I$, we also have $L P_s L P_t=0$. In the previous sum this inserts the character giving the sign of conjugation of $p$ by $L$. Inverting the four local characters shows that restricting $p$ to any specified letter contributes one fourth of the total, for each fixed $r$. Hence a category of $j$ letters yields the multiplier $1_{\text{category}}-j/4$ giving a zero sum. Group these by the category of $r$ at the marked site, then sum over the mark. Also, when the two letters are in the same category of size $j>1$, use $1_{p_i=r_i}-1/j$ on that category. The checker multiplies all these equations by $12d_t$, using 12 in the first equation already multiplied by $d_t$.

## Nonnegative tests

Write $\Pi_s=(I+(-1)^sG)/2$. For a site $i$, put
$$
 C_{i,s}=\Pi_s-\sum_{L=I,X,Y,Z} L_i P_{s\oplus f_i(L)} L_i,
$$
where $f_i(L)=1$ exactly when $L_i$ anticommutes with $G$. All four terms are mutually orthogonal projections in the indicated physical sector. Consequently $P_s,C_{i,s}$ and their spin reversals are positive. Spin reversal negates every odd-weight Pauli coefficient.

Choose one such center $M$, or the sum of $C_{i,s}$ over the active or inactive sites. For each row use a real linear combination $B$ of $x_p^a\sigma_p$. The matrix with entries $\mathrm{Re}\,\mathrm{Tr}(B^* M B')$ is positive semidefinite, also after the orbit average. Its summands are computed by **terms** with the words in the row, center and column slots in that order.

* For $P_s$ the central multiplier is $d_s$. For each $\Pi_s$ it is 64 on the two words $I,G$, using the sector coefficient which already includes the sign at $G$.
* For each inactive mark subtract $4d_s$ for a blank central letter, zero otherwise. Summing over such marks gives $4(7-m-h)d_s$.
* For each active mark, a central $I$ or $Z$ subtracts $2d_s$ in sector $s$ and $2d_{1-s}$ or $-2d_{1-s}$, respectively, in the opposite sector. Other central letters contribute zero to the subtraction. The two subtractions after summing over active marks are $2(m-t)d_s$ and $2(m-t-2z)d_{1-s}$.

For an unmarked row the coefficient selects a word profile and a sector. Extra factors are products over disjoint sites or pairs. On a selected site use $1_X-1_Y$, and on a selected pair use the signed difference of category patterns $01$ and $10$. **weights** counts the local types with the product of the row and column factors. Free sites have factor one. For a separately marked test use the profile on the remaining sites. At an active mark use the two separate letters $I,Z$, or the sum or difference of $X,Y$. At an inactive mark use $I$ or $X$ separately. The particular row lists are included in the files. No completeness claim about the filters is needed.

## Reproduction

Run `python3 -I -B check.py` from this directory with Python 3.10 or later. Each compressed file contains signed equation multipliers and integer symmetric matrices specified by their lower triangles. **positive** eliminates positive pivots. At each step the entrywise floor in the subtracted term incurs a symmetric matrix error with entries of magnitude below one. On the remaining $r$ coordinates its operator norm is at most $r$, so subtracting $rI$ bounds the exact Schur complement from below. Positive pivots throughout certify positive definiteness. The total contraction must therefore be nonnegative. In each case the printed constant plus the absolute sum of all other coefficients is strictly negative, giving the contradiction.
