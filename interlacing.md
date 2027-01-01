# An interlacing condition for every pair

Assume a seven-qubit code of dimension 25 detecting every one-site error. The two marginal states at any chosen sites have the same positive eigenvalues $p\ge q>0$, $p+q=1$, by [Qian and Yu](https://github.com/OpenRSI-Foundation/physics-commons/issues/3922). See also [the Lean proof of marginal equality and saturation](Saturation.lean). The calculation below is separate.

In the marginal eigenbases write the four $32\times25$ encoder blocks, in order $00,01,10,11$, as $A,B,C,D$. Put $T=B^*B=C^*C$, using the equal probabilities of zero at the two sites. List its eigenvalues with multiplicities in ascending order. Then
$$
  p t_j\le q t_{j+7}\quad(1\le j\le18).
$$
Indeed the normalized block columns $[A;C]/\sqrt p$ and $[B;D]/\sqrt q$ are isometries with orthogonal images by detection at the second site. Their range projections sum to at most the identity. The upper-left block gives $BB^*/q\le I-AA^*/p$. The spectrum on the left is seven zeros followed by $t_j/q$. Since $A^*A=pI-T$, the spectrum on the right is $t_j/p$ followed by seven ones. Eigenvalue monotonicity at positions 8 through 25 proves the inequality, including endpoints with repeated eigenvalues.

For $p>q$, every interval $[a,pa/q)$ with $a>0$ contains at most seven eigenvalues with multiplicity. Since $T\le qI$, iteration also gives
$$
 t_j\le q(q/p)^{\lfloor(25-j)/7\rfloor}.
$$
For $p=q$ the interlacing inequality follows from sorting alone.
