# A Bell outcome has rank at least six with arbitrary local means

This strengthens the [rank-four exclusion](impure.md) by also excluding rank five in the biased case. The seven-qubit code has dimension 25 and must detect all one-site errors. We require no symmetry or purity assumption.

We use the [two parts of the encoder and trace conventions](bell.md), replacing the assumptions about zero local means as follows. If a Bell outcome has rank five, rotate that outcome to the singlet. There is a 20-dimensional triplet subcode $B$. Its states are symmetric on the pair, so the two marginals agree. By [Qian and Yu](https://github.com/OpenRSI-Foundation/physics-commons/issues/3922), all seven marginals have a common Bloch length $s$ with $r=s^2\le5/413$. Thus $0\le s<111/1000$. The four tests use closed subintervals $[a,b]$ partitioning that range.

## Operator identities

Let $d=20,\ k=5$. Write $\lambda_i$ for the three coefficients of the marginal on remaining site $i$, $L$ for a single-site Pauli, and $\lambda_L$ for its compression scalar. Write $K_j$ for the three collective generators on the triplet, oriented so their scalars are $m_j$. Then $\|m\|^2=r$. Put
$$
 K_m=\sum m_jK_j,\quad T_\lambda=\sum_L\lambda_L L,\quad
 W_X=\sum_jK_jXK_j=T_X-X^\Gamma,\quad
 \Phi(X)=\sum_{i=1}^5\sum_{L_i=I,X,Y,Z}L_i X L_i .
$$
Here the identity occurs five times. On a shell of weight $w$, $\Phi$ acts by $20-4w$.

The relative generators between the two marked qubits still have zero compression. This gives $QE=0$. We still have $E^2=E,\ Q^2=Q,\ ED=ER=0,\ QR=R$. For the collective generators the three block equations are $B^*K_j B=m_j I,\ B^*K_j F=0,\ F^* K_j F=m_j I$. On the other five sites they are $B^*LB=\lambda_L I,\ B^*LF=0,\ F^*LF=\lambda_L I-C^*LC$. Consequently
$$
 E W_D=D W_E=E\Phi(D)=D\Phi(E)=0,\quad
 E W_E=E K_m,\quad D W_D=D K_m,\quad E\Phi(E)=5E+E T_\lambda .
$$
The program contracts these operator equations with individual shells of the nine labels of the [pure test](bell.md). Their special components obey
$$
 K_m=64(A_E)_0/d,\quad T_\lambda=32(T_E)_1/d,\quad
 (A_D)_0=(k/d)(A_E)_0,\quad
 (R+T_D)_1=(k/d)(T_E)_1 .
$$
These are ordinary Pauli expansions. Each $K_j$ has squared norm two for the ordinary triplet trace. In particular
$\tau((A_E)_0^2)=d^2r/192$ and
$\tau((T_E)_1^2)=5d^2r/32$.

In the trace equations of the pure test replace $g(E,E)$ and $b_f(E,E)$ by $d+dr$ and $5dr$, and $g(D,D)-b(D,D)$ by $kr$. With $f$ denoting the same noise multiplier $15-4w$ as in that test, the remaining noise equation becomes
$$
 b_f(D,D)-\sum_L\tau(RLRL)=5kr-\frac{64}{d}\tau((T_E)_1 R_1) .
$$
The cross term is obtained by expanding the square of $\lambda_L I-C^*LC$. We also use
$\mathrm{Tr}R^3+\mathrm{Tr}D^3=k-3t+3\mathrm{Tr}R^2$,
since $F^*F=I-C^*C$.

## Positivity and the interval bounds

For any physical site the sum of the four Pauli translates of a code projector is at most $(1+s)I$ by the orthogonal conditional images in a marginal eigenbasis. For the triplet subcode on the special pair all four images are orthogonal to the full pair space times $Q$, so their sum is at most $(1+b)(I-Q)$. For the full code average also over the swap, giving diagonal blocks $R,E+D$. Thus use the positive centers of the pure test with $H,Y$ replaced by
$$
 (1+b)(I-Q)-T_E,\qquad (1+b)I-R-T_E-T_D .
$$
The identity in the two remaining-site erasure complements also has factor $1+b$.

The operator $K_m$ has norm $s$ and $F^* K_m F=rI$. This gives $F^*F\ge sI$ for $s>0$, and the same inequality is trivial for zero. Thus $R\le (1-s)Q$. Use $(1-a)Q-R$ as a center. The chord bound $(a+b)s\ge r+ab$ implies
$$
 k(a+b-ab)-kr-(a+b)t\ge0,\qquad
 (a+b-ab)t-rt-(a+b)\mathrm{Tr}R^2\ge0 .
$$
Evaluate $rt$ by multiplying the identity for $\tau((A_E)_0^2)$ by $32R_0=tI$.

## The extra test near zero

On the first interval, distinguish one of the five remaining sites $i$ and average over that choice. Set $M_i=\sum_{L\text{ at }i}\lambda_L L$. For a label $X$ set
$$
 O_X=\tfrac12\mathrm{Tr}_i X,\qquad
 Z_X=\tfrac{1}{2b}\mathrm{Tr}_i(M_i X) .
$$
These act on four remaining sites, with the triplet factor when present. Retain the trace convention on five sites by inserting a dummy identity at site $i$. The two conditional maps $B_\pm$ have orthogonal images, $B_\pm^*B_\pm=(1\pm s)I/2$, and both images are orthogonal to both conditional images of $F$. Therefore
$$
 4O_E^2=O_E+bZ_E,\quad O_E O_D=O_E Z_D=0,\quad
 Z_E O_D=Z_E Z_D=0.
$$
For the **ordinary** trace with dummy site we have
$$
 \mathrm{Tr}(O_E Z_E)=dr/(2b),\qquad
 \mathrm{Tr}(Z_E^2)=dr(1+r)/(4b^2).
$$
These follow by summing the two eigenvalue contributions with the conditional probabilities above. The latter formula is bounded using $1\le1+r\le1+b^2$.

For a positive $X$ the matrices $O_X\pm Z_X$ are positive, since $\|M_i\|\le b$. For the full projector the exact weighted erasure complement on the other six sites is
$$
 (1-r)I-4O_P+4b Z_P\ge0.
$$
In the same eigenbasis the subtracted part is $1-r$ times the projection onto the two conditional images. Replacing $r$ by $a^2$ in the first term and taking diagonal blocks gives the centers for $E+D$ and $R$. Other marked centers are $O_X\pm Z_X$ for $X=E,D,R$.

Rows in these blocks use either $O_X,Z_X$, or the three other Pauli components contracted with the positive matrix $I-\lambda_i\lambda_i^\mathsf T/b^2$ on the two row indices. This last Gram is a sum of ordinary Grams, by factoring that real positive matrix. In the verifier labels $j,j+10,j+20$ denote these choices. With no mark in a triple product the four-site moment is the five-site one multiplied by the fraction of possible blank sites. With two transverse row indices and a blank center, use the fraction of sites occupied by those two equal letters, and subtract the $Z,Z$ term. All other contractions are kept as new moments, except for
$\tau(Z_{T_E,0})=dr/b$
and $Z_{T_D,0}=(k/d) Z_{T_E,0}-Z_{R,0}$, immediate from the first-weight components above.

## Verification

Use the [row filters](../parity/proof.md) on five or four sites and the [triplet vector contraction](../swap/proof.md) for the two triplet erasure centers. The normalized Hilbert–Schmidt norm of each label is at most two by component projection, the operator bounds for $T_E,T_D$, and the bounds on the projections and their diagonal blocks. The marked coordinates contract that norm. For three labels at most 32,768 remains a conservative bound on the absolute trace moment. Indeed Cauchy–Schwarz for the convolution of the Pauli coefficients costs at most $\sqrt{4^5}=32$, the ordinary five-site trace contributes 32, the normalized triplet product contributes at most $\sqrt3$, and the three label norms contribute at most $2^3$. The same proof applies to the transverse coordinates, retaining their three components in the row norms.

The program reconstructs the linear identities and the nonnegative tests. It uses integer dual matrices with the [rounded Schur complement verification](../involutions/proof.md) and rational evaluation. No solver status or approximation tolerance is used.

Run `python3 -I -B general.py` from this directory with Python 3.10 or later. The [four intervals](general.txt) cover zero to 0.111 without a gap. In each case the constant plus the entire upper bound on the nonconstant remainder is strictly negative. This contradicts nonnegativity. The rank-four and smaller cases are covered in [the preceding test](impure.md).
