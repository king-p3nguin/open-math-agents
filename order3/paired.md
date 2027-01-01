# Six pairs with an equal-bit codeword

Suppose a rank-25 code has an order-three product symmetry on all seven sites. Use the local coordinates and charge labeling of [the sector proof](proof.md). For at least six of the 21 pairs of sites there must exist a nonzero codeword in sector two on which the two bits always agree. The codeword may depend on the pair. This does not imply a symmetry on either of the two sites.

## A determinant bound

By the preceding exclusions the profile has to be $(7,7,11)$. Write the isometric encoder of sector two as 42 rows $x_e,y_e$, indexed by edges $e$ of the complete graph on seven sites. Here $x_e$ corresponds to the set of ones $e$, and $y_e$ to its complement. For each edge put
$$
 d_e=\|x_e\|^2\|y_e\|^2-|x_e y_e^*|^2
     =P_{e,e}P_{\bar e,\bar e}-|P_{e,\bar e}|^2.
$$
These are nonnegative, with $d_e>0$ exactly for linearly independent rows.

In this profile we may average the [cubic tests](cubic.md) also over simultaneous bit complementation. This exchanges sectors zero and one, preserving all dimensions. The positive center $6P_{ww}-I$ applies to both weights 1 and 6. In addition to the ordinary equalities the test keeps the single quadratic polynomial $D$ given by the average of $d_e$. It does **not** assert $D=0$.

Run `python3 -I -B paired.py` next to the other tests. The integer multiplier of this additional polynomial in **P77.json.gz** is
$$
 c=-6927734849959776747520 .
$$
All remaining contributions $L$ come from vanishing identities and squares, so $L\ge0$. The exact check of the 2,104 rows including this polynomial and 7,138 squares on 1,500 Grams gives
$$
 8(L+cD)\le-705053303769833713477,\qquad
 D\ge\frac{705053303769833713477}{55421878799678213980160}>0.01272 .
$$
For any occupied edge, a diagonal entry of $I-2\operatorname{Tr}_i P$ at a singleton $j\ne i$ gives $P_{ij,ij}\le1/2-P_{j,j}\le 1/3$. Complementation gives the other bound $P_{\bar e,\bar e}\le1/3$. Thus $d_e\le1/9$, and at least three edges have independent rows. For the next argument just one such edge suffices.

## The graph argument

At site $i$, the vanishing of the compression of the corresponding $Z$, together with the fact that each of weights 2 and 5 has probability $1/2$ on sector two, gives
$$
 \sum_{e\ni i} x_e^* x_e = \sum_{e\ni i} y_e^*y_e.
$$
Consequently both families of six rows have the same span $S_i$. Write $s_i=\dim S_i\le6$. When $\dim(S_i+S_j)\le10$, its annihilator in the 11-dimensional logical space supplies a nonzero codeword. Indeed both rows vanish on it for every edge meeting $i$ or $j$, which suffices for the bits to agree.

If $s_i\le5$, this works for all six choices of $j$. A nonzero row at edge $ij$ belongs to the intersection, and if both rows vanish then $s_j\le5$. Hence assume $s_i=6$ at every vertex. The two lists at a vertex are related by a unitary change of rows, since the two rectangular matrices have identical column Grams. In particular, a row $y_e$ proportional to $x_e$ is a unit scalar multiple of it by row independence. Put $D_e=x_e^*x_e-y_e^*y_e$. The active edges with $D_e\ne0$ are precisely those with $d_e>0$. On each such edge $S_i,S_j$ intersect in at least two dimensions, so that pair works.

It remains to check the case of fewer than six active edges. Their graph is nonempty, and at every vertex the incident matrices add to zero, so no vertex has degree one. There is only one nontrivial component since two cycles require at least six edges. With as many vertices as edges this component is a cycle, necessarily even by alternation of the nonzero matrices. With fewer vertices than edges, the only possibility is the complete graph on four vertices minus one edge. In that graph the two degree-two vertices force opposite values on the ends of each path joining the two degree-three vertices through them. Adding the equations at the degree-three vertices then gives twice the common edge value equal to zero, a contradiction.

Thus the remaining graph is a four-cycle. All four matrices $D_e$ agree up to sign. Their common two-dimensional range, identified with a row space by adjunction, is contained in all four $S_i$ because $\operatorname{ran}D_e=\operatorname{span}(x_e^*,y_e^*)$. Hence all six pairs of those four sites work, as claimed.
