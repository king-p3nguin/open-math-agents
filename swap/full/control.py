"""Direct nonempty rank-24 control in the same sector coordinates."""
from pathlib import Path
from itertools import product, combinations
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from data import S,E,G,coords,V,check,wt
for i,ps in enumerate(E):
    shifts=[0,*ps]
    # Attach four Bell labels to Q and its three single-site translates.
    # The list records the label and the *physical* five-site basis index.
    vectors={(a,s^shifts[a]) for a in range(4)for s in S}
    check(len(vectors)==24,'number of distinct basis vectors')
    for a,w in vectors:
        for j,b in product(range(5),range(1,4)):
            check((a,w^E[j][b-1])not in vectors,'residual expectation')
        for b in range(1,4):
            check((a^b,w)not in vectors,'paired expectation on either site')
        check((w^shifts[a])in S,'character')
    r=[sum(a>0 and (w^shifts[a])==s for a,w in vectors)for s in V]
    check(sum(r)==18,'triplet rank')
    for s in V:
        for line in E:
            check(sum(r[s^a]for a in [0,*line])<=3,'residual dimensions')
        check(sum(r[s^a]+int((s^a)in S)for a in shifts)<=4,'paired dimensions')
    def weight(g):return wt(G[g])+2*int(any((a&g).bit_count()%2 for a in shifts))
    def trace(g):return sum((-1)**((s&g).bit_count())*(r[s]+int(s in S))for s in V)
    cost=sum(trace(g)**2*(2 if weight(g)<4 else 1)for g in range(1,32)if weight(g)<=5)
    check(cost<=24*(80-3*24),'weight budget at rank 24')
    print('Site',i,'has rank 24 and zero compression for all 21 Pauli errors. Cost',cost)
