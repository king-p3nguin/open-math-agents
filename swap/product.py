"""Check the Pauli labels of the canonical five-qubit projection.
This uses the standard library on Python 3.10 and later.
"""
from itertools import permutations,product
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'five'))
from combinatorics import R,parity,plus,wt,check,I

G={I}
for x in R:
    G|={plus(g,x) for g in G}
check(len(G)==32,'span')
counts=Counter(wt(x)for x in G)
check(counts=={0:1,3:10,4:15,5:6},'weights')
central={u for u in product(range(4),repeat=5) if not any(parity(u,x)for x in R)}
check(G==central,'centralizer')
print('Centralizer equals span. Weight counts:',sorted(counts.items()))
p=[(0,)+t for t in permutations((1,2,3))]
found=[]
for g in product(p,repeat=5):
    if all(tuple(r[z]for r,z in zip(g,x)) in R for x in R):
        found.append(g)
check(found==[(p[0],)*5],'permutations')
print('Identity is the only unsigned axis permutation preserving the support.')
for i in range(5):
    rows=[x for x in R if wt(x)==4 and x[i]==0]
    check(len(rows)==3 and all({x[j]for x in rows}=={1,2,3} for j in range(5) if i!=j),'axes')
print('All checks passed.')
