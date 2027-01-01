"""Cubic tests for one parity symmetry. Run python3 -I -B check.py.
Only integer calculations are used. See proof.md for the definitions.
"""
import gzip
import json
import sys
from collections import defaultdict, Counter
from functools import cache
from itertools import product, permutations
from pathlib import Path

def require(c):
    if not c:raise ValueError('certificate failed')

def positive(n,v):
    require(len(v)==n*(n+1)//2 and all(type(x)==int for x in v))
    a=[v[i*(i+1)//2:(i+1)*(i+2)//2] for i in range(n)]
    # Round down the subtracted term. Subtract r I to dominate the
    # symmetric rounding error on the remaining r coordinates.
    for i in range(n):
        x=a[i][i]
        require(x>0)
        for j in range(i+1,n):
            y=a[j][i]
            for k in range(i+1,j+1):
                a[j][k]-=y*a[k][i]//x
            a[j][j]-=n-1-i

def freeze(x):
    return tuple(map(freeze,x)) if type(x)==list else x

L=range(4)
def cat(a):
    return 0 if a==0 else 1 if a==3 else 2
def nonzero(a):
    return int(a!=0)
def triple(i,j,t):
    return tuple(map(cat if t else nonzero,(i,i^j,j)))
A=tuple(sorted({triple(i,j,1) for i,j in product(L,repeat=2)}))
B=tuple(sorted({triple(i,j,0) for i,j in product(L,repeat=2)}))
require(len(A)==10 and len(B)==5)
def plus(a,b):return tuple(sorted(a+b))
def prod(a,b):
    d=Counter()
    for i,x in a.items():
        for j,y in b.items():d[plus(i,j)]+=x*y
    return {k:x for k,x in d.items() if x}
@cache
def weights(t,n,tag):
    l,js=tag
    require(0<=l<=n and l+2*len(js)<=n)
    c={():1}
    def v(i):return (0,1,-1,0)[i]
    h=cat if t else nonzero
    def pair(i,j):return int(h(i)==0 and h(j)==1)-int(h(i)==1 and h(j)==0)
    for _ in range(l):
        d=Counter()
        for i,j in product(L,repeat=2):d[(triple(i,j,t),)]+=v(i)*v(j)
        c=prod(c,d)
    for r in js:
        require(r==0)
        d=Counter()
        for i,j,k,b in product(L,repeat=4):
            d[plus((triple(i,j,t),),(triple(k,b,t),))]+=pair(i,k)*pair(j,b)
        c=prod(c,d)
    z=Counter((triple(i,j,t),)for i,j in product(L,repeat=2))
    for _ in range(n-l-2*len(js)):c=prod(c,z)
    return c

def corners(a,b):
    return tuple((sum(v[i]==1 for v in a),sum(v[i]==2 for v in a),sum(v[i]for v in b))for i in range(3))
def zero(v,m):return v[0] in (0,m) and v[1:]==(0,0)
@cache
def info(a,b,m):
    w=corners(a,b)
    if sum(q.count(2)==2 and q.count(1)==1 for q in a)+b.count((1,1,1)) & 1:return None
    if any(y%2 or min(x,m-x-y)+y+z==1 for x,y,z in w):return None
    return w

# Canonicalization uses slot permutations and multiplication of
# any two words by the parity operator.
pi=list(permutations(range(3)))
inv=list(product([0,1],repeat=2))
def sw(x,h):return x if not h or x==2 else 1-x
@cache
def rota(a):
    return [tuple(sorted(tuple(sw(row[i],u[i]) for i in p)for row in a))
            for p in pi for x,y in inv for u in [(x,y,x^y)]]
@cache
def rotb(b):
    return [tuple(sorted(tuple(row[i]for i in p)for row in b))for p in pi]
@cache
def orbit(a,b,m):
    z=rota(a);w=rotb(b)
    key=min((x,w[i//4])for i,x in enumerate(z))
    sel=[i for i,x in enumerate(z) if (x,w[i//4])==key]
    return key,sel
@cache
def var(a,b,s):
    m=len(a);t=info(a,b,m)
    if t is None:return None,0
    f=tuple(zero(w,m)for w in t)
    if all(f):return None,(-1)**sum(k for k,h in zip(s,t)if h[0])
    key,idx=orbit(a,b,m)
    found={}
    for j in idx:
        p=pi[j//4];x,y=inv[j%4];u=x,y,x^y
        w=tuple(0 if f[i] else s[i]for i in p)
        e=sum(s[i]*(int(bool(t[i][0])) if f[i] else u[i]) for i in range(3))
        if found.setdefault(w,(-1)**e)!=(-1)**e:return None,0
    k=min(found)
    return (key,k),found[k]

def equalities(total,m,d,cert):
    g={freeze(t):v for t,v in cert}
    require(all(type(x)==int for x in g.values()))
    for a,h in weights(1,m,(0,())).items():
      for b,w in weights(0,7-m,(0,())).items():
        p=info(a,b,m)
        if p is None:continue
        i,j,r=p
        q=Counter({('all',):12})
        for name,rows in [('a',a),('b',b)]:
            n=2 if name=='a' else 3
            for x,y,z in rows:
                for l,k in enumerate((1,1,2) if n==2 else (1,3)):
                    q[name,z,l]+=12*int(x==l)-3*k
                if x==z==(2 if n==2 else 1):
                    q[name,'same']+=12*int(y==0)-12//n
        for s,t,u in product((0,1),repeat=3):
            T=sum(g.get((r,s,t,u,l),0)*v for l,v in q.items())*d[t]
            if s==t and j==(0,0,0):
                T-=128*12*g.get((r,s,t,u,('all',)),0)
            if T:
                key,sign=var(a,b,(s,t,u))
                total[key]+=sign*T*w*h

def terms(tag,rows,m,d):
    marked=tag[0]=='M'
    if marked:
        _,v,t,u,s,l=tag
        require(v in (0,1))
        z=1-v
        pairs=[[(0,1),(3,1)],[(1,1),(2,1)],[(1,1),(2,-1)]] if v else [[(0,1)],[(1,1)]]
        picks=pairs[u]
    else:
        t,(c,s,l)=tag
        require(c in ('P','A','O'))
        v=z=0;picks=[(0,1)]
    require(s in (0,1) and l in (0,1))
    S=weights(1,m-v,t[0]);D=weights(0,7-m-z,t[1])
    for a,x in S.items():
     for b,y in D.items():
        p,q,r=corners(a,b)
        for (i,f),(j,h)in product(picks,repeat=2):
            w=triple(i,j,v)
            Y=plus(a,(w,)) if v else a
            Z=plus(b,(w,)) if z else b
            W=info(Y,Z,m)
            if not W:continue
            u0=(i if i in (0,3)else 1,p) if marked else p
            u1=(j if j in (0,3)else 1,r) if marked else r
            if u1>u0:continue
            U=M=0
            val=64 if zero(W[1],m)else 0
            if marked:
                U=val-(2 if v else 4)*d[s]
                M=(-2 if i==j else 2)*d[1-s] if v else 0
            elif c=='P':U=d[s]
            elif c=='A':
                U=val*m-2*(m-q[1])*d[s]
                M=-2*(m-q[1]-2*q[0])*d[1-s]
            else:U=val*(7-m)-4*(7-m-q[2])*d[s]
            base=x*y*f*h*(-1)**(l*sum(W[1]))
            yield Y,Z,u0,u1,U*base,M*base

def check(g):
    coeff,grams=json.loads(gzip.decompress(Path(__file__).with_name(g+'.json.gz').read_bytes()))
    m,k=int(g[0]),int(g[1:])
    d=k,25-k
    tot=defaultdict(int)
    equalities(tot,m,d,coeff)
    count=0
    for tag,rows,v in grams:
        tag=freeze(tag);rows=freeze(rows)
        positive(len(rows),v)
        count+=len(rows)
        ix={x:i for i,x in enumerate(rows)}
        s=tag[-2] if tag[0]=='M' else tag[1][1]
        for Y,Z,p,q,u,w in terms(tag,rows,m,d):
            for a,b in product((0,1),repeat=2):
                i=ix.get((p,a));j=ix.get((q,b))
                if i is None or j is None or i<j:continue
                mult=v[i*(i+1)//2+j]*(1 if i==j else 2)
                if not mult:continue
                for c,h in ((s,u),(1-s,w)):
                    if not h:continue
                    key,r=var(Y,Z,(a,c,b))
                    tot[key]+=mult*h*r
    base=tot.pop(None,0)
    error=sum(map(abs,tot.values()))
    print(g,'eq',len(coeff),'grams',len(grams),'pivots',count,'constant',base,'error',error,flush=True)
    require(base+error<0)
    for f in (weights,info,rota,rotb,orbit,var):f.cache_clear()
if __name__=='__main__':
    for g in sys.argv[1:] or ['415','416','515','516','722']:check(g)
