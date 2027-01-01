"""Finite part of the five-qubit classification. Python 3.10+, standard library."""
from collections import defaultdict,Counter
from itertools import combinations,permutations,product
from fractions import Fraction
def check(test,label):
    if not test:raise ArithmeticError(label)
def tableaux():
    rows=set(range(4));F=range(3)
    def admissible(A):
        D=[dict(zip(sorted(rows-{i}),a)) for i,a in enumerate(A)]
        return all({(D[i][k]-D[j][k])%3 for k in rows-{i,j}}=={1,2}
                   for i,j in combinations(range(4),2))
    found=[A for A in product(permutations(F),repeat=4) if admissible(A)]
    A=found[0]
    check(set(found)=={tuple(tuple(p[u] for u in a) for a in A)
                   for p in permutations(F)},'table orbits')
    print('Tables with the first row and column normalized:',len(found))
I=(0,)*5
def wt(x):return sum(bool(k)for k in x)
def plus(x,y):return tuple(a^b for a,b in zip(x,y))
def parity(x,y):return sum(a!=b and a*b!=0 for a,b in zip(x,y))%2
def shift(w):
    a=tuple('IXYZ'.index(c)for c in w)
    return sorted(set(a[i:]+a[:i] for i in range(5)))
R={I:3}
for w,v in [('IZYYZ',1),('IXZZX',1),('IYXXY',-1),('ZXYYX',2),('ZZZZZ',-2)]:
    for x in shift(w):R[x]=v
def mul(x,y):
    # The coefficient is a power of i, given here by its exponent mod four.
    return plus(x,y),sum(1 if (b-a)%3==1 else -1
            for a,b in zip(x,y) if a*b and a!=b)%4
def sandwich(u):
    C=Counter()
    for x,a in R.items():
        v,f=mul(x,u)
        for y,b in R.items():
            z,g=mul(v,y)
            C[z,(f+g)%2]+=a*b*(-1)**(((f+g)%4)//2)
    return {k:c for k,c in C.items() if c}
def labels():
    check(sandwich(I)=={(x,0):16*a for x,a in R.items()},'idempotence')
    for p in product(range(4),repeat=5):
        if wt(p)==1:check(not sandwich(p),'purity')
    L={x for x in R if wt(x)==4}
    for x,y in combinations(L,2):
        check(sum(a==b!=0 for a,b in zip(x,y))==int(x.index(0)!=y.index(0)),
              'agreement property')
    G=[I]
    for x in sorted(L):
        if x not in G:G+=[plus(x,t)for t in G]
    check(set(G)==L|{I} and len(G)==16,'group')
    check(all(not parity(x,y) for x,y in combinations(G,2)),'commutation')
    check({tuple((i%3+1) if i else 0 for i in x) for x in G}==set(G),'axis cycle')
    C={x for x in product(range(4),repeat=5) if all(not parity(x,g) for g in G)}
    check(C=={plus(g,(i,)*5) for g in G for i in range(4)} and len(C)==64,'centralizer')
    print('Reference projection verified. Commuting labels:',len(G),'centralizer:',len(C))
    return G
def rank(M):
    basis={}
    for row in M:
        r=list(map(Fraction,row))
        for i,v in sorted(basis.items()):
            r=[a-r[i]*b for a,b in zip(r,v)]
        if any(r):
            i=next(i for i,x in enumerate(r)if x)
            basis[i]=[a/r[i] for a in r]
    return len(basis)
def dot(x,y):return (-1)**((x&y).bit_count()%2)
def characters(G):
    holes=[[i for i,g in enumerate(G)if not g[k]] for k in range(5)]
    choices=defaultdict(set)
    for T in combinations(range(16),6):
        if any(abs(sum(dot(g,t)for t in T))!=2 for g in range(1,16)):continue
        if any(sorted(sum(dot(a^t,g)for g in H for t in T) for a in range(16))
               !=[0]*4+[8]*12 for H in holes):continue
        dims=[]
        for h in (1,2,3):
            M=[[dot(t,g) for t in T]for g,x in enumerate(G) if wt(plus(x,(h,)*5))==3]
            dims.append(6-rank(M))
        check(sorted(dims)==[0,0,1],'logical line')
        choices[1+dims.index(1)].add(T)
    check(sorted(choices)==[1,2,3],'all orientations')
    for i,Ts in sorted(choices.items()):
        T=min(Ts)
        check(len(Ts)==16 and Ts=={tuple(sorted(t^x for t in T))for x in range(16)},
              'one orbit per direction')
        print('Logical axis',i,'translations',len(Ts),'representative',T)
if __name__=='__main__':
    tableaux()
    characters(labels())
    print('PASS. A single orbit up to local unitary conjugacy.')
