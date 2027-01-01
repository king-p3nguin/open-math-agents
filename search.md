# What the searches establish

## A reproducible residual

For an orthogonal rank-25 projector $P$, put
$$
 F(P)=\sum_E\left\|PEP-\frac{\operatorname{Tr}(PE)}{25}P\right\|_F^2,
$$
summing over the 21 single-site Paulis. Detection is equivalent to $F=0$. Numerical optimization of isometries used 134 starts and 572 refinements, including varying the marginal bias and extending rank-24 starts. Ten of 34 control runs at rank 24 had an analogous residual below $10^{-7}$.

[frame25.json](frame25.json) contains 128 rows, each with 25 pairs of Gaussian integer coordinates. For that matrix $A$, put $P=A(A^*A)^{-1}A^*$. The [exact check](check_candidate.py) computes the Gram determinant and adjugate by fraction-free elimination, checks positivity of the pivots and the inverse, and evaluates the traces in 25 dimensions. It gives
$$
 2.469441142306 < F(P) < 2.469441142308.
$$
This disproves detection for this particular frame. It supplies no positive lower bound over the Grassmannian. Even a much smaller single positive value would not establish the arbitrary-tolerance statement.

## Gaps and discarded tests

* Pair saturation alone leaves room in the rank estimates. Partial-transpose symmetry of one pair Gram and its extremal second moment do not force separability, as the [explicit example](flat.md) shows. An anchored fourth-moment test and five-copy invariant relaxations did not yield a separating certificate. A small numerical violation gives no exact feasibility claim.
* In a swap sector with singlet rank six, fixing the optimal code still leaves a 19-space in the triplet tensored with its 26-dimensional orthogonal complement. Third moments of the triplet blocks and selected residual errors did not rule it out. Adding adjacent swaps or imposing the surviving three-site split also left gaps. Excluding these cases alone would still allow scalar pair commutants.
* In an early finite search, an invalid pruning rule treated the signs on an error triangle as compatible in a common frame. This rule was removed. The [replacement check](swap/full/proof.md) uses the actual phases and diagonal constraints. The unrestricted enumeration of the 187 shift cases is available with `--full`. It is exhaustive for the stated order-32 group **with** a pair symmetry.
* A control code caught a duplicated sector sign in an early involution calculation. The normalized coefficient at the involution already carries the sign. The [sector certificates](involutions/proof.md) use the corrected normalization.
* A biased control caught a missing factor $1+r$ in a marked erasure calculation, where $r$ denotes the squared Bloch length. The [Bell-outcome proof](corr/general.md) uses the corrected trace $dr(1+r)/(4b^2)$ and independent integer certificate checks. The early outputs of these three faulty tests are excluded.

## Remaining question

Is there any 25-dimensional code with the original scalar compression property? A complete negative argument has to cover arbitrary local means and codes with no extra symmetry. A complete positive argument could give an exact projector, or establish the specified approximation property for **every** positive tolerance.
