"""Prepare integer inputs using only the five-qubit Pauli expansion."""
import sys
from itertools import permutations,product
from pathlib import Path
from operator import xor
from functools import reduce
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'five'))
from combinatorics import I,R,wt,parity,plus,mul,check
V=range(32)
G=[I]
phase=[0]
gens=[]
for x in R:
    if x in G:continue
    gens.append(x)
    tail=[mul(u,x) for u in G]
    phase.extend([(a+b)%4 for a,(_,b)in zip(phase,tail)])
    G.extend([u for u,k in tail])
check(len(G)==32 and all(k%2==0 for k in phase),'commuting generators')
check(len(set(G))==32 and all(plus(G[i],G[j])==G[i^j]for i in V for j in V),'binary model')
def character(i):
    return sum((-1)**((i&j).bit_count()+phase[j]//2)*R.get(x,0)for j,x in enumerate(G))
s=[character(i)for i in V];check(set(s)=={0,16},'eigenvalues')
S={i for i in V if s[i]}
check(len(S)==6,'singlet rank')
def shift(j,k):
    x=I[:j]+(k,)+I[j+1:]
    return sum(parity(y,x)<<i for i,y in enumerate(gens))
E=[[shift(i,k)for k in range(1,4)]for i in reversed(range(5))]
check(len(set(sum(E,[])))==15 and all(reduce(xor,t)==0 for t in E),'five lines')
check(not ({x^y for x in S for y in S}&set(sum(E,[]))),'detection')
def extend(t):
    p=[0]
    for x in t:p+=[y^x for y in p]
    return p
X=extend([t[0]for t in E])
check(set(X)==set(V),'X error basis')
coords=[X.index(i)for i in V]
def symmetries():
    # Find explicit linear maps preserving the lines and carrying S to a translate.
    for pi in permutations(range(5)):
        for t in product(*(E[i] for i in pi)):
            y=extend(t)
            if len(set(y))!=32:continue
            m=[y[i]for i in coords]
            if any(set(m[k]for k in line)!=set(E[j])for j,line in zip(pi,E)):continue
            if any({m[k]^z for k in S}==S for z in V):
                yield m
def types():
    left={tuple(sorted((u,v,u^v)))for u in V for v in V}
    if '--all' in sys.argv:return sorted(left)
    maps=list(symmetries())
    check(len(maps)==120,'number of equivalences')
    chosen=[]
    while left:
        t=min(left);chosen.append(t)
        left-={tuple(sorted(m[i]for i in t))for m in maps}
    check(len(chosen)==11,'representatives')
    return chosen
if __name__=='__main__':
    reps=types()
    print(*sorted(S))
    print(*sum(E,[]))
    print(*[wt(x)for x in G])
    print(*coords)
    print(len(reps))
    for t in reps:print(*t)
