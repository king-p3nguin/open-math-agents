# Excluding rank five at a Bell outcome

This argument assumes a pure rank-25 seven-qubit code. A Bell outcome means contraction with an arbitrary maximally entangled vector on any two sites. Combined with [the rank-21 exclusion](proof.md), this proves a lower bound of **six** on every Bell outcome rank. The argument allows the code to mix singlet and triplet. It makes no symmetry assumption.

## Two parts of the encoder

By local basis changes take the outcome to be the singlet, and use [the singlet and three triplet coordinates](../swap/proof.md). Suppose its rank is five. Take the first 20 logical coordinates to span the kernel of the singlet contraction, and choose orthonormal bases. The encoder is then
$$
 \begin{pmatrix}0&C\\ B&F\end{pmatrix}.
$$
The lower row uses the triplet tensored with the five remaining sites. Thus
$B^*B=I_{20}$, $B^*F=0$, $C^*C+F^*F=I_5$.
Define
$$
 E=BB^*,\quad D=FF^*,\quad R=CC^*,\quad
 Q=\operatorname{proj}_{\operatorname{ran} C},\quad t=\operatorname{Tr}R.
$$
In particular $0\le t\le5$. Neither $D$ nor $R$ needs to be a projection. The difference of corresponding Paulis on the two sites connects the singlet to one triplet coordinate, with zero triplet block. Its detection between the two columns gives $B_a^* C=0$ for each of the three slices $B_a$. Hence $(I_3\otimes Q)E=0$.

Write $T_X=\operatorname{Tr}_3 X,\ A_X=(X-X^\Gamma)/2,\ S_X=X-T_X/3-A_X$ for $X=E,D$, as in [the swap calculation](../swap/proof.md). Use normalized trace on the triplet and ordinary trace on the other five sites, denoted together by $\tau$. We suppress tensor identities. Define
$$
 b(X,Y)=3\tau(XY)=\tau(T_XT_Y)/3+3\tau(S_X S_Y)+3\tau(A_X A_Y),
 \qquad
 g(X,Y)=\tau(T_X T_Y)+6\tau(A_X A_Y).
$$
For the three collective generators $K_{ab}=i(e_{ab}-e_{ba})$ on the triplet,
$\sum K_{ab}Y K_{ab}=T_Y-Y^\Gamma$.
Thus $g(X,Y)-b(X,Y)=3\sum\tau(XK_{ab}YK_{ab})$. Compression of every collective generator vanishes within each encoder column and between them. This gives $b=g$ on all three pairs $EE,ED,DD$.

For an expression $b(X,Y)$ let $b_f(X,Y)$ denote its sum over equal-weight Pauli components on the five sites, with multiplier $15-4w$ at weight $w$. This equals $3\sum_L\tau(X L Y L)$ for the fifteen single-site Paulis $L$. Detection gives $B^*LB=B^*LF=0$ and $F^*LF=-C^*LC$. In particular $b_f(D,D)=\sum_L\tau(RLRL)$.

## Equalities and centers

The thirteen basic linear equalities in **verify5.py** are
$$
\begin{array}{lll}
 \tau(Q^2)=5,&\tau(QT_E)=0,&\tau(QR)=t,\\
 b(E,E)=20,&g(E,E)=20,&b_f(E,E)=0,\\
 b(E,D)=0,&g(E,D)=0,&b_f(E,D)=0,\\
 \tau(R^2)-b(D,D)=2t-5,&g(D,D)=b(D,D),&
 b_f(D,D)=\sum_L\tau(RLRL),\\
 \tau(R+T_D)=5.
\end{array}
$$
The equation in the fourth row on the left follows by squaring $F^*F=I_5-C^*C$ and taking traces. Since $t$ varies, also multiply the last identity by selected quadratic moments. In the scalar shells $Q_0=5I/32,\ T_{E,0}=20I/32$. The weight-one components of $T_E$ and $R+T_D$ vanish by detection on the other five sites. The constant shells of $A_E,A_D$ vanish by the collective generators. These are the substitutions in **add**.

Use the positive centers
$$
 \begin{gathered}
 E,\quad D,\quad Q,\quad R,\quad Q-R,\quad
 H=I-Q-T_E,\quad Y=I-R-T_E-T_D,\\
 H-2A_E,\quad Y-2A_E-2A_D,\quad
 T_E-E^\Gamma,\quad T_D-D^\Gamma,\\
 I-4\mathcal E_i(E+D),\qquad I-4\mathcal E_i(R).
 \end{gathered}
$$
Here $\mathcal E_i$ replaces one of the five remaining sites by its normalized trace times the identity. To justify $H,H-2A_E$, use the code projection with singlet block $Q$ and triplet block $E$. This projection detects all errors on the two selected sites with zero compression. In fact the collective generators vanish by the condition on $B$, and the relative generators by $B_a^*Q=0$. Detection on the remaining five sites is not required for this step. Apply the two-site erasure argument of the swap calculation.

For $Y,Y-2A_E-2A_D$, take the average of the actual code projector and its swap conjugate, which has diagonal blocks $R,E+D$ and zero off-diagonal blocks. The inequalities for the erasure complements are linear in the projector. They hold for each original summand, so they also hold for the average. The two final centers follow the same way by taking the respective diagonal blocks of an erasure complement on one of the five remaining sites. The other centers are positive by the definitions and by the collective-generator sum.

## Exact verification

Use the same [five-site row filters](../parity/proof.md) and [vector contraction](../swap/proof.md) as for the swap calculation. The additional vector tests here occur only for $I-4\mathcal E_i(E+D)$. The labels 0 through 8 denote $I,Q,T_E,S_E,A_E,R,T_D,S_D,A_D$ in order. The scalar shells and imaginary skew coefficients follow the same permutation and parity rules. The bound 32,768 on each moment still holds. In particular $T_D\le I$ by $Y\ge0$, and the projection to symmetric traceless or skew coefficients contracts the Hilbert–Schmidt norm. The two scalar inequalities on $t$ contribute the first two one-dimensional Grams.

Run `python3 -I -B verify5.py` from this directory. **k-five.json.gz** gives integer multipliers, and [the exact output](test5.txt) checks 344 Grams and 3,751 positive pivots. The negative constant has magnitude at least 2,500,000,000,002,074, while the entire remainder is bounded by 3,193,867,359. Hence the combination of equalities and nonnegative Gram contractions is strictly negative. This is a contradiction. The calculation uses the Python standard library, and is not a Lean proof.
