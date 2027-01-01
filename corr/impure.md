# Every Bell outcome has rank at least five, with arbitrary local spectra

Let the code have rank 25 and satisfy the distance-two conditions with arbitrary scalars. By the [equal-spectrum result and bias estimate](https://github.com/OpenRSI-Foundation/physics-commons/issues/3922), all sites have a common Bloch length $s$ and $s^2\le 5/413$. In particular $s<1/9$. The result also covers $s=0$.

Rotate the specified maximally entangled vector to the singlet. Every codeword in the kernel of the contraction lies in the triplet, so if this kernel is nonzero the marginals on the first two sites agree in these coordinates. For rank at most three take any $d=22$ dimensions of the kernel. For rank four take the full $d=21$ dimensional kernel. Write $P$ for the triplet projector of these $d$ dimensions. For $d=21$ let $Q$ project onto the four-dimensional singlet image in the five-site space. For $d=22$ set $Q=0$. The relative one-site generators have zero compression, which yields $P(I_3\otimes Q)=0$ just as in [the rank-five calculation](bell.md).

## Allowing nonzero scalars

Use the notation $P=T/3+S+A$, $\tau,\Gamma,K_{ab}$ from [the triplet reduction](../swap/proof.md). The collective generators compress to scalars with sum of squares $s^2$, since they act as half the sum of corresponding Pauli operators on the two sites. The fifteen errors on the remaining five sites similarly have scalars with sum of squares $5s^2$. The usual trace relations become
$$
 \begin{aligned}
 \tau(T^2)/3+3\tau(S^2)+3\tau(A^2)&=d,\\
 \tau(T^2)+6\tau(A^2)&=d+ds^2,\\
 \sum_{w=0}^5(15-4w)\big[\tau(T_w^2)/3+3\tau(S_w^2)+3\tau(A_w^2)\big]&=5ds^2 .
 \end{aligned}
$$
In addition
$$
 \tau(T_1^2)=5d^2s^2/32,\qquad \tau(A_0^2)=d^2s^2/192.
$$
The first equality extracts the fifteen one-site coefficients. For the second use the three generators on the triplet as an orthogonal basis of imaginary skew matrices, each with ordinary squared norm two. The corresponding coefficients in $A_0$ are the compression scalars multiplied by $d/64$. If $Q\ne0$ we also include $\tau(Q^2)=4$ and $\tau(QT)=0$. There is no detection condition imposed on $Q$.

For a chosen physical site $i$, write $\Phi_i(X)$ for the sum of the four Pauli translates, including the identity. The two conditional maps of the encoder of $P$, in the site's marginal eigenbasis, have orthogonal images and squared scale factors $(1\pm s)/2$. Hence $\Phi_i(P)\le(1+s)I$ since $\Phi_i(P)$ is twice its partial trace tensored with the local identity. On either selected site, all the translates are orthogonal to the whole pair space tensored with the range of $Q$. We may therefore subtract them from $\frac{10}{9}(I-Q)$. Averaging the two inequalities gives the positive centers
$$
 H=\tfrac{10}{9}(I-Q)-T,\qquad H-2A.
$$
The other centers are $P,\ T-P^\Gamma,\ Q$ if present, and $\tfrac{10}{9}I-\Phi_i(P)$ on the five remaining sites, including the vector test with that last center.

## Checking

Run `python3 -I -B impure.py`. It uses the same row filters and absolute bound 32,768 on the moments as in the swap calculation, now keeping the first weights of the scalar labels and weight zero for $A$. The additional variable $s^2$ is bounded by one. The [output](impure.txt) verifies 1,566 positive integer pivots in total. The upper bounds for the resulting nonnegative linear combinations are strictly negative for both $d=22$ and $d=21$. These two contradictions exclude every Bell rank from zero through four. The proof relies on exact integer and rational checks outside Lean.
