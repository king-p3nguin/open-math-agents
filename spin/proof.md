# Four spin pairs forced by a pure candidate

This condition concerns a pure $((7,25,2))$ code $C$. Let $J=(iY)^{\otimes7}$ and let $\Theta v=J\bar v$, so that $\Theta^2=-I$. There are four orthonormal vectors $v_1,\ldots,v_4$ in $C$, each of which has the following properties.

* The two-dimensional space spanned by $v$ and $\Theta v$ detects **every operator on two sites**. Equivalently this pair can correct arbitrary one-site errors. The vector $\Theta v$ need not belong to $C$.
* Put $a_j=\sum_{|p|=j}\langle v,\sigma_p v\rangle^2$ using Hermitian Pauli words with no phases. For $t=a_2$ one has
$$
  (a_0,\ldots,a_7)=(1,0,t,7+t,21-2t,42-2t,42+t,15+t),\qquad 0\le t\le7.
$$
* At least one of the four vectors additionally satisfies $\|P\Theta v\|^2\le\operatorname{Tr}(P\Theta P\Theta^{-1})/4$.

No assertion is made that this criterion suffices to settle the rank-25 question. The upper bound on $t$ below applies to each such pair without using the larger code.

## Existence

On the projective space of any 22-dimensional complex subspace of $C$, impose the 21 homogeneous equations $v^t J E v=0$, one for every one-site Pauli $E$. They have a common zero by the projective dimension theorem. Equivalently the generated homogeneous ideal has height at most 21 by Krull's height theorem, so its radical cannot be the irrelevant maximal ideal of height 22. Choose the vectors successively in the orthogonal complement of their predecessors. The available dimensions are 25, 24, 23 and 22. The last trace bound follows by summing the four quantities over orthonormal spin reversals, a subset of an orthonormal basis of $\Theta C$.

For any Pauli word $E$ of weight $w$, spin reversal multiplies it by $(-1)^w$, and $(JE)^t=(-1)^{w+1} JE$. The off-diagonal compression entry is therefore zero for weight zero and two by skew symmetry, and for weight one by construction. The diagonal entries for even weights agree, and for weight one both vanish by purity. Products of two one-site errors are in the span of these words. This proves the error-correction assertion.

## The five-square bound

The short certificate in **check.py** uses unnormalized Pauli coefficients $x_p=\langle v,\sigma_p v\rangle$. Write $R=vv^*$, $R'= \Theta R\Theta^{-1}$. In particular $R=2^{-7}\sum_p x_p \sigma_p$. Let $D_p$ denote the **average** of
$$
 x_u x_v x_w\,2^{-7}\mathrm{Tr}(\sigma_u\sigma_v\sigma_w)
$$
over triples whose local multiplicities are $p=(e,a,b,c,h)$. Here $u,v,w$ label words, distinct from the state vector. The five patterns are all blank, identical letters in slots 12, 13 or 23 with the other blank, and all three distinct active. Take the real part everywhere. There are $7!\,3^{a+b+c}6^h/(e!a!b!c!h!)$ such triples. Their weights are $i=a+b+h,\ j=a+c+h,\ k=b+c+h$. Odd $h$ gives zero, as does a word of weight one. Otherwise a permutation of the three slots leaves the average unchanged. For a given $h$ their three weights determine all five counts.

The first equations use $R^{\otimes2}\mathrm{Swap}=R^{\otimes2}$. To see the crossing matrix in the check, insert $\mathrm{Swap}=\frac12\sum_l\sigma_l\otimes\sigma_l$ at each site. For fixed local output $u,v,w$, inputs are $u\oplus l,v\oplus l,w$, with the Pauli labels $I,X,Y,Z=0,1,2,3$ and bitwise exclusive-or. The multiplier before the factor $1/2$ is
$$
 \phi(u,u\oplus l,l)\phi(v,v\oplus l,l)
 \frac{\phi(u,v,w)}{\phi(u\oplus l,v\oplus l,w)},
 \qquad \phi(x,y,z)=\operatorname{Tr}(\sigma_x\sigma_y\sigma_z)/2.
$$
Summing for $l=0,1,2,3$ gives the rows of **cross**. Uniform averaging over the colors of the letters and positions gives the product of these rows on the averaged variables.

Next take $B=R$ or $R'$. Use $RB=R$ or zero respectively and $R E B=0$ for every one-site Pauli $E$. Multiply $RB$ against a weight-$k$ shell of $R$ and take the trace. In the triple sum spin reversal of the middle factor contributes $(-1)^j$. The right side after clearing powers of two is $128 a_k$ or zero. For the three zero rows use the same expansion of $R E B$.

* If the third word is blank on the chosen site, append $E$ there and sum over the three axes, giving $3e-a$.
* If it is active there, use that letter as $E$ and delete it from the third word. This reverses the order of the two last local letters, giving $b+c-h$.
* On such an active site one may instead append $E$ immediately after $B$, retaining the third word, and sum the three choices of $E$. Conjugation of the middle letter gives $3b-c-h$. Subtract the preceding row and divide by $-2$ for $c-b$.

For positivity, select $l$ sites, then $j$ disjoint ordered pairs of other sites. For a Pauli word $u$ multiply the following real factors to obtain $f(u)$.

* Use $(1_{X}-1_Y)/\sqrt2$ at each selected site.
* On each pair use $1/\sqrt2$ for blank-active, $-1/\sqrt2$ for active-blank, zero otherwise.
* Leave all other sites unrestricted.

For a list of real shell weights $s$, let $W(l,j,s)$ be the average of
$$
  \left\|\sum_u f(u)s_{|u|} x_u \sigma_u v\right\|^2
$$
over site permutations and independent permutations of axes. It is nonnegative. In this expansion the row and column are slots one and three. The center is $R$. The pattern polynomials for a free site, selected site and ordered pair are respectively $E+3A+3B+3C+6H,\ B-H,\ 3EB+6EH-9AC$. The exponents of $E,A,B,C,H$ correspond to $e,a,b,c,h$. Indeed these coefficients are the sums of the two filter factors over the local colorings, with the trace phase already included in $D_p$. Multiply the factors and evaluate each monomial as $s_i s_k D_p$.

The check eliminates 42 of the 49 variables by the displayed identities, verifies the eight shells and proves the following equality, where the shell lists give only nonzero entries.
$$
\begin{aligned}
 7-t={}&\tfrac{43}{462}W(0,0,\{2:2,3:-1\})
        +\tfrac{116}{99}W(0,1,\{3:5,6:3\})\\
       &+\tfrac{35}{2376}W(1,1,\{2:6,4:-5\})
        +\tfrac{105}{44}W(1,2,\{3:3,5:-1\})\\
       &+\tfrac{805}{132}W(0,3,\{3:5,4:2\}).
\end{aligned}
$$
The sign of each multiplier is strict. This proves the upper bound on $t$. Run `python3 -I -B check.py` in this directory. Only standard-library integer and rational arithmetic is used. The argument has not been formalized in Lean.
