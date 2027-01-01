"""Exact control using a cyclic charge-one subspace and a charge-two subspace."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cubic import Case,check
from itertools import product
from math import factorial,prod,lcm
from collections import Counter,defaultdict
from fractions import Fraction as F

def cyclic():
    seed=((0,1,2),(0,4,5),(0,3,6),(2,4,5),(1,3,6))
    return [{127^sum(1<<((i+k)%7)for i in t)for t in seed}|{1<<k}for k in range(7)]

def test(rows,charge):
    # Disjoint sets, normalized uniform amplitudes
    check(len(set.union(*rows))==sum(map(len,rows)),'disjoint')
    deg=len(rows[0])
    check(all(len(g)==deg for g in rows),'common normalization')
    for r in rows:
        check(all(x.bit_count()%3==charge for x in r),'charge')
        for i in range(7):
            check(2*sum((x>>i)&1 for x in r)==deg,'Z compression')
            check(all(x^(1<<i) not in set.union(*rows)for x in r),'off-diagonal')
    q=Case(tuple(len(rows) if i==charge else 0 for i in range(3)))
    q.setup()
    nz=sum((list(product(row,repeat=2))for row in rows),[])
    lookup=defaultdict(list)
    counts=Counter()
    def key(x,y):return (x&~y,y&~x)
    for x,y in nz:
        lookup[key(x,y)].append((x,y))
        if x==y:counts[q.p[x.bit_count()]]+=1
    for (x,y),(a,b) in product(nz,repeat=2):
        if key(x,y)==key(b,a):counts[q.z(x,y,a,b)]+=1
        if (x&~y)&(a&~b) or (y&~x)&(b&~a):continue
        pos=(x&~y)|(a&~b);neg=(y&~x)|(b&~a)
        for u,v in lookup[neg&~pos,pos&~neg]:
            z=q.tri(x,y,a,b,u,v)
            check(z is not None,'balance')
            counts[z]+=1
    def orbit(row):
        return factorial(7)//prod(factorial(m)for m in Counter(row).values())
    norm=Counter()
    for k,i in q.orbit.items():norm[i]+=orbit(k)
    from itertools import combinations_with_replacement
    bal=[0,3,6,9,12,15]
    for k in combinations_with_replacement(bal,7):
        x,y,a,b=(sum(1<<j for j,v in enumerate(k)if (v>>h)&1)for h in range(4))
        t=q.z(x,y,a,b)
        if t is not None:norm[t]+=orbit(k)
    values=[F(0)]*len(q.index)
    values[0]=F(1)
    from math import comb
    for key,j in q.index.items():
        if j==0:continue
        if key[0]=='diag':values[j]=F(counts[j],deg*comb(7,key[1]))
        else:values[j]=F(counts[j],norm[j]*deg**(3 if key[0]=='cubic' else 2))
    den=lcm(*(v.denominator for v in values))
    U=[int(v*den)for v in values]
    def value(row):return sum(U[j]*h for j,h in row)
    check(not any(value(t)for t in q.eq),'equations')
    for tag,n,M in q.ps:
        H=[[0]*n for _ in range(n)]
        for i,j,row in M:H[i][j]=H[j][i]=value(row)
        prev=1
        for i in range(n):
            d=H[i][i];check(d>=0,('negative diagonal',tag,i,d))
            if not d:check(not any(H[i][i:]),'zero pivot');continue
            for j in range(i+1,n):
                for k in range(j,n):
                    t,r=divmod(d*H[j][k]-H[i][j]*H[i][k],prev)
                    check(not r,'integer remainder')
                    H[j][k]=t
            prev=d
    print('PASS.',q.d,len(q.eq),'equations',len(q.ps),'Grams',len(q.index),'moments',flush=True)
if __name__=='__main__':
    test(cyclic(),1)
    test([{x,127^x} for x in range(128)if x.bit_count()==2],2)
