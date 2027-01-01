"""Exact cubic entry test. No input is read from a numerical solver."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify import Double,put,check,hist,w
from collections import Counter
from itertools import combinations_with_replacement as cwr, permutations as perms, product, combinations
from math import gcd,comb
from functools import cache
import gzip,json

class Triple(Double):
    def __init__(self,d):
        super().__init__(d,3,'s')
        self.sym=d[0]==d[1]
        self.orbit={}
        self.modes='PWVR'
    def tri(self,*args):
        if any((w(x)-w(y))%3 for x,y in zip(args[::2],args[1::2])):return None
        # The balanced six-bit categories are sufficient statistics under site permutations.
        bits=tuple(sum(((x>>i)&1)<<j for j,x in enumerate(args))for i in range(7))
        if any(w(u&21)!=w(u&42) for u in bits):return None
        key=tuple(sorted(bits))
        if key in self.orbit:return self.orbit[key]
        i=self.ind(('cubic',key))
        for a in actions(self.sym):
            k=tuple(sorted(a[j]for j in bits))
            check(self.orbit.setdefault(k,i)==i,'cubic orbit')
        return i
    def certify(self,eq,blocks):
        self.setup()
        check(len(eq)==len(self.eq)and len(blocks)==len(self.ps),'proof dimensions')
        out=Counter()
        def add(weights,c):
            check(type(c)==int,'scalar')
            for j,value in weights:out[j]+=value*c
        for a,r in zip(eq,self.eq):add(r,a)
        for A,(tag,d,M)in zip(blocks,self.ps):
            for x in A:check(len(x)==d and all(type(i)==int for i in x),'integer vector')
            for i,j,g in M:
                c=sum(x[i]*x[j]for x in A)
                add(g,c if i==j else 2*c)
        # Scale the final estimate by eight.
        cost=[0]*4
        for key,j in self.index.items():
            deg=0 if j==0 else 1 if key[0]=='diag' else 3 if key[0]=='cubic' else 2
            cost[deg]+=abs(out[j]) if deg else out[j]
        t=8*cost[0]+4*cost[1]+2*cost[2]+cost[3]
        print(self.d,len(self.index),'coefficients',len(self.eq),'equations',len(self.ps),'Grams',sum(map(len,blocks)),'squares')
        print('constant and absolute sums at degrees 1,2,3:',*cost)
        print('eight times the upper bound:',t)
        check(t<0,'negative certificate')
        self.total=t

@cache
def actions(symmetric):
    out=[]
    for p in perms(range(3)):
        for rev,flip in product(range(2),range(1+int(symmetric))):
            seq=[2*p[k//2]+(k%2^rev)for k in range(6)]
            out.append(tuple(sum((((h>>i)&1)^flip)<<j for j,i in enumerate(seq))for h in range(64)))
    return out

def unpack(L):
    return tuple(sum(h[i]<<k for k,h in enumerate(L))for i in range(4))
bal=tuple(h for h in product([0,1],repeat=4)if h[0]+h[2]==h[1]+h[3])
bias=tuple(h for h in product([0,1],repeat=4)if h[0]+h[2]+1==h[1]+h[3])
def tests(n):
    for k in cwr(bal,n):yield unpack(k)
@cache
def partitions(n,h=7):
    if n==0:return [()]
    return [(a,)+t for a in range(1,min(h,n)+1)for t in partitions(n-a,a)if len(t)<3]
@cache
def tab(n):
    if not n:return {():[((),[0],[1])]}
    res={}
    for p in partitions(n):
        subs=[];r=0
        for a in p:subs.append(list(range(r,r+a)));r+=a
        cols=[[t[i]for t in subs if i<len(t)]for i in range(p[0])]
        L=[]
        def signs(col):
            for perm in perms(col):
                a=list(range(n))
                for k,t in zip(col,perm):a[k]=t
                yield tuple(a),(-1)**sum(x>y for x,y in combinations(perm,2))
        ops=[]
        for x in product(*(signs(c)for c in cols if len(c)>1)):
            seq=tuple(range(n));sgn=1
            for q,s in x:seq=tuple(seq[i]for i in q);sgn*=s
            ops.append((seq,sgn))
        for parts in product(*(cwr(range(3),d)for d in p)):
            if any(a>=b for v,u in zip(parts,parts[1:])for a,b in zip(v,u)):continue
            rows=Counter()
            for x in product(*(sorted(set(perms(t)))for t in parts)):
                y=sum(x,())
                for q,s in ops:rows[sum(y[i]<<(2*j)for j,i in enumerate(q))]+=s
            k=gcd(*rows.values());check(k,'nonzero row')
            r=sorted((a,b//k)for a,b in rows.items()if b)
            L.append((sum(parts,()),[a for a,b in r],[b for a,b in r]))
        res[p]=L
    check(sum(len(v)**2 for v in res.values())==comb(8+n,n),'tableaux')
    return res
@cache
def rec(p,i,j):
    # Gather the pairs of words by counts of joint letters. The three bits
    # in each digit suffice since there are at most seven positions.
    n=sum(p)
    L=tab(n)[p]
    _,a,b=L[i]
    _,x,y=L[j]
    count=Counter()
    for u,r in zip(a,b):
        for v,s in zip(x,y):
            key=sum(1<<(3*(3*((u>>(2*k))&3)+((v>>(2*k))&3)))for k in range(n))
            count[key]+=r*s
    return tuple((k,h) for k,h in count.items() if h)

digits={u:tuple((x,a,b)for x,a,b in product([0,1],repeat=3)if a-b-x==u)for u in [-2,-1,0,1]}
def letter(s,i,j): # conjugate first coefficient
    x,a,b=digits[s][i];y,u,v=digits[s][j]
    return b,a,x,y,u,v
def pack(wrds):
    return tuple(sum(h[i]<<k for k,h in enumerate(wrds))for i in range(6))
@cache
def loc(s,h):
    return pack([letter(s,i//3,i%3)for i in range(9)for _ in range(h>>(3*i)&7)])
def shift(k,t):return tuple(i<<k for i in t)
@cache
def rr(s,p,a,b,sh):
    return tuple((*shift(sh,loc(s,h)),f)for h,f in rec(p,a,b))
def ltr(s,g):
    return tuple(sum(a)for a in zip(*(digits[s][i]for i in g))) if g else (0,0,0)
class Case(Triple):
 def layers(self):
    for x,y,u,v in tests(7):
        m=self.z(x,y,u,v)
        if m is None:continue
        k=w(x)%3
        for p,n in enumerate(self.d):
            g=Counter({m:-n})
            for i in range(p,8,3):
                for a in hist(i):put(g,self.tri(x,y,u,v,a,a))
            self.append(g)
        g=Counter({m:-1})
        for i in range(k,8,3):
            for a in hist(i):put(g,self.tri(x,a,a,y,u,v))
        self.append(g)

    for a,b,u,v in tests(6):
        for f in bal:
            x=a+64*f[0];y=b+64*f[1];i=u+64*f[2];j=v+64*f[3]
            m=self.z(x,y,i,j)
            if m is None:continue
            if x+y+i+j>=256:continue
            g=Counter({m:-1})
            for t in range(64):
                if w(t)%3==w(x)%3:put(g,self.tri(x,t,t,y,i,j),2)
            self.append(g)
            for k in range(3):
                g=Counter({m:-self.d[k]})
                for t in range(64):
                    if w(t)%3==k:put(g,self.tri(x,y,i,j,t,t),2)
                self.append(g)
        for f in bias:
            x=a+64*f[0];y=b+64*f[1];i=u+64*f[2];j=v+64*f[3]
            if w(i)%3!=w(j)%3:continue
            g=Counter()
            for t in range(64):
                if w(t)%3==w(x)%3:put(g,self.tri(x,t,t+64,y,i,j))
            self.append(g)
 def setup(self):
    Double.setup(self)
    if self.sym:
        for i in range(4):self.append(Counter({self.p[i]:1,self.p[7-i]:-1}))
        for x,y,u,v in tests(7):
            i=self.z(x,y,u,v);j=self.z(127-x,127-y,127-u,127-v)
            if i!=j and i is not None:self.append(Counter({i:1,j:-1}))
    self.layers()
    for name in self.modes:
        self.do(name)
 def do(self,tag):
    m=1 if tag=='R' else 0
    n=7-m
    # fixed numbers u,v of the two extreme charges
    for u in range(n+1):
     for v in range(n-u+1):
        if self.sym and v>u or u+v>7:continue
        for a in range(n-u-v+1):
            b=n-u-v-a
            if self.sym and u==v and a>b:continue
            for A,X in tab(a).items():
              for B,Y in tab(b).items():
                limit=7
                if sum(A[1:]+B[1:])>limit:continue
                for mark in (list(digits)if m else[None]):
                    for h in ([0,1]if m else [-1]):
                        ij=([j for j,(x,_,_) in enumerate(digits[mark])if x==h]if m else [0])
                        r=[]
                        for i,(e,*_) in enumerate(X):
                          z=ltr(0,e)
                          for j,(f,*_) in enumerate(Y):
                           g=ltr(-1,f)
                           for k in ij:
                            w0=digits[mark][k]if m else (0,0,0)
                            if (z[1]+g[1]+w0[1]+u-z[2]-g[2]-w0[2]-v)%3:continue
                            l=z[0]+g[0]+w0[0]+v
                            r.append((i,j,k,l))
                        if len(r):self.make(tag,A,B,u,v,mark,h,r)
 def make(self,tag,A,B,u,v,mark,h,rows):
    s=sum(A);t=s+sum(B)
    m=mark is not None
    fixed=shift(t,pack([letter(1,0,0)]*u+[letter(-2,0,0)]*v))
    mrk={(k,l):tuple(x+y for x,y in zip(fixed,shift(6,letter(mark,k,l)))) if m else fixed for k in range(len(digits[mark])if m else 1)for l in range(len(digits[mark])if m else 1)}
    def gram(i,j):
        r,c,k,_=i;d,e,l,_=j
        L=rr(0,A,r,d,0);R=rr(-1,B,c,e,s)
        a,b,x,y,p,q=mrk[k,l];W=Counter()
        for f1,f2,f3,f4,f5,f6,F in L:
          for g1,g2,g3,g4,g5,g6,G in R:
            i1=a+f1+g1;i2=b+f2+g2;i3=x+f3+g3;i4=y+f4+g4;i5=p+f5+g5;i6=q+f6+g6
            v=F*G
            if tag=='P':put(W,self.tri(i1,i2,i3,i4,i5,i6),v)
            elif tag=='R':
                if i3==i4:put(W,self.z(i1,i2,i5,i6),v)
                put(W,self.tri(i1,i2,i3,i4,i5,i6),-2*v)
                put(W,self.tri(i1,i2,i3^64,i4^64,i5,i6),-2*v)
            elif tag in ('W','V'):
                if i3==i4:put(W,self.z(i1,i2,i5,i6),v if tag=='W'else -v)
                put(W,self.tri(i1,i2,i3,i4,i5,i6),v*(-2 if tag=='W'else 6))
            elif tag=='I':
                if i3==i4:put(W,self.z(i1,i2,i5,i6),v)
            else:raise RuntimeError('method')
        return W
    for wt in ((2,5)if tag=='W'else (tuple(i for i,d in [(6,self.d[0]),(1,self.d[1])]if d==7)if tag=='V'else(-1,))):
        self.block((tag,A,B,u,v,mark,h,wt),[r for r in rows if wt<0 or r[3]==wt],gram)

if __name__=='__main__':
    file=Path(__file__).with_name('D67.json.gz')
    Case((6,7,12)).certify(*json.loads(gzip.decompress(file.read_bytes())))
    print('PASS. Profile (6,7,12) is excluded.')
