"""Integer tests for the seven-site order-three problem, no dependencies."""
from pathlib import Path
from collections import Counter
from functools import cache
from itertools import product
from math import comb
import gzip,json
def check(b,msg):
    if not b:raise ArithmeticError(msg)
N=7
w=int.bit_count
U=range(128)
bit=tuple(1<<i for i in range(7))
def put(z,key,k=1):
    if key!=None and k:z[key]+=k
def hist(k):
    return tuple(i for i in U if w(i)==k)
def poly(V):
    return [(k,v)for k,v in V.items()if v]
@cache
def basis(n,j):
    # antisymmetrize the first 2j coordinates in consecutive pairs
    s=[[[]for k in range(n+1)]for h in range(n+1)]
    def sign(x):
        a=1
        for i in range(j):
            t=x>>(2*i)&3
            if t in (0,3):return 0
            if t==2:a=-a
        return a
    u=[(x,sign(x))for x in range(1<<n)if sign(x)]
    for x,a in u:
        for y,b in u:
            s[w(x)][w(y)].append((x,y,a*b))
    return s

class Test:
 def __init__(self,d,c=3,keep=''):
    self.d=d;self.c=c;self.keep=keep;self.eq=[];self.ps=[];self.n=0
    self.index={('one',):0}
    self.p=([self.ind(('diag',k))for k in range(8)])

    self.seen=set()
 def ind(self,t):return self.index.setdefault(t,len(self.index))
 @cache
 def z(self,x,y,u,v):
    if w(x)%self.c!=w(y)%self.c or w(u)%self.c!=w(v)%self.c:return None
    if (x&~y)!=(v&~u) or (y&~x)!=(u&~v):return None
    a=w(x&y);b=w(u&v)
    l=w(x&y&u)
    e=w(x&~y);f=w(y&~x)
    return self.ind((l,min(a,b)-l,max(a,b)-l,min(e,f),max(e,f)))
 def append(self,t):
    g=tuple(sorted(poly(t)))
    if g and g not in self.seen:self.eq.append(g);self.seen.add(g)
 def diag(self):
    for c,k in enumerate(self.d):
        t=[i for i in U if w(i)%self.c==c]
        for u in (None,*[(1<<i)-1 for i in range(8)]):
            for flag in range(1 if u==127 else 2 if u==None or u==0 else 3):
                g=Counter()
                put(g,0 if u==None else self.p[w(u)],-k)
                for i in t:
                    r=1 if not flag else 2*int(bool(i& (1 if flag==1 else 64)))
                    put(g,self.p[w(i)]if u==None else self.z(i,i,u,u),r)
                self.append(g)
        for m in range(c,8,self.c):
            x=(1<<m)-1
            for b in (1,64):
                g=Counter();put(g,self.p[m],-1)
                for y in t:
                    if y&b:put(g,self.z(x,y,y,x),2)
                self.append(g)
    for k in range(7):
        x=(1<<k)-1;g=Counter()
        for y in range(64):put(g,self.z(x,y,y+64,x+64))
        self.append(g)
 def block(self,name,rows,f):
    M=[]
    for i,a in enumerate(rows):
        for j,b in enumerate(rows[:i+1]):
            z=tuple(sorted(poly(f(a,b))))
            if z:M.append((i,j,z))
    if not M:return
    u=sorted(set(i for i,j,z in M)|set(j for i,j,z in M))
    M=tuple((u.index(i),u.index(j),z)for i,j,z in M)
    if ('ps',M)in self.seen:return
    self.seen.add(('ps',M))
    self.ps.append((name,len(u),M))
 def scalar(self):
    for e in range(8):
     for f in range(min(e,7-e)+1):
        if (e-f)%self.c:continue
        a=((1<<e)-1)<<(7-e)
        b=((1<<f)-1)<<(7-e-f)
        n=7-e-f
        for j in range(n//2+1):
            s=basis(n,j)
            def gram(u,v):
                g=Counter()
                if u<0:put(g,0)
                elif v<0:put(g,self.p[u],comb(7,u))
                else:
                    for x,y,m in s[u][v]:put(g,self.z(x|a,x|b,y|b,y|a),m)
                return g
            r=([-1]if e==f==j==0 else [])+list(range(j,n-j+1))
            self.block(('scalar',e,f,j),r,gram)
 def physical(self):
    for m in range(8):
        for l in range(8-m):
            a=((1<<l)-1)<<m;t=(1<<m)-1
            for j in range(m//2+1):
                s=basis(m,j)
                def gram(u,v):
                    g=Counter()
                    for x,y,z in s[u][v]:
                        put(g,self.z(a|x,a|y,a|(t^x),a|(t^y)),z)
                    return g
                for c in range(self.c):
                    self.block(('phys',m,l,j,c),[k for k in range(j,m-j+1)if k%self.c==c],gram)
 def setup(self):
    self.diag();self.scalar();self.physical()
@cache
def op(tag,x,y):
    # scale positive operators
    S=[]
    if tag[0]=='t':return op(tag[1:],127^y,127^x)
    if tag=='P':return [(x,y,1)]
    if tag=='V':return [(x,y,6),(-1,-1,-int(x==y))]
    if tag=='W':return [(x,y,-2),(-1,-1,int(x==y))]
    if tag[0]=='R':
        i=1<<(7-int(tag[1]))
        if (x^y)&i:return []
        for c in [0,i]:S.append((x&~i|c,y&~i|c,-2))
        if x==y:S.append((-1,-1,1))
        return S
    raise KeyError(tag)
def cm(n):
    return [(m,l,m*0+((1<<m)-1),((1<<l)-1)<<m)for m in range(n+1)for l in range(n-m+1)]
class Double(Test):
 def val(self,x,y,u,v):
    if x<0:
        if u<0:return 0
        return self.p[w(u)] if u==v else None
    if u<0:return self.p[w(x)] if x==y else None
    return self.z(x,y,u,v)
 def pair(self,Z,x,y,u,v,alpha,g):
    a,b=Z
    for i,j,r in op(a,x,y):
        for k,h,l in op(b,u,v):
            if r*l:put(g,self.val(i,j,k,h),alpha*r*l)
 def tensor(self,p,q,S=None,T=None,mrk=0):
    n=7-mrk
    for m,l,a,b in cm(n):
     for pat in product([0,1,2],repeat=mrk):
        d=sum(u<<(6-j) for j,u in enumerate(pat)if u==1)
        e=b|sum(1<<(6-j) for j,u in enumerate(pat)if u==2)
        # a is set of non-special bits fixed to have row total one, d special bits with this property
        for j in range(m//2+1):
            f=basis(m,j)
            def gram(r,t):
                g=Counter()
                k,l=r;i,o=t
                for x,y,z in f[k][i]:
                    self.pair((p,q),e|x|l,e|y|o,e|(x^a)|(l^d),e|(y^a)|(o^d),z,g)
                return g
            for c in range(self.c):
                rows=[]
                for i in range(j,m-j+1):
                 for r in range(1<<mrk):
                    h=r<<n
                    if h&~d:continue
                    if p.startswith('R')and h&64:continue
                    qt=q[1:]if q.startswith('t')else q
                    if qt.startswith('R')and h&(1<<(7-int(qt[1]))):continue
                    if (i+w(h))%self.c!=c:continue
                    if S is not None and i+w(e|h)not in S:continue
                    bwt=m-i+w(e|(d^h))
                    if T is not None and (7-bwt if q.startswith('t')else bwt)not in T:continue
                    rows.append((i,h))
                if rows:self.block((p,q,m,w(e),pat,j,c),rows,gram)
 def rankconditions(self):
    # trace^2 <= rank * sum squares on each diagonal weight block of one erasure complement
    for m in range(7):
        c=m%3;j=(c+1)%3
        cap=sum(comb(6,i)for i in range(c,7,3))-self.d[c]-self.d[j]
        A=[x for x in range(64)if w(x)==m]
        cap=min(cap,len(A));g=Counter()
        for x in A:
            for y in A:
                self.pair(('R1','R1'),x,y,y,x,cap,g)
                self.pair(('R1','R1'),x,x,y,y,-1,g)
        self.block(('rank',m),[0],lambda *_:g)
        if cap==0:
            p=Counter()
            for x,y,c in op('R1',A[0],A[0]):put(p,self.val(x,y,-1,-1),c)
            self.append(p)
    # layer 6 (or 1) has eigenvalue 1/6 on all but at most one occupied dimension
    for v,r in [(6,self.d[0]),(1,self.d[1])]:
        S=hist(v);g=Counter()
        for x in S:
            for y in S:
                put(g,self.z(x,y,y,x),36)
                put(g,self.z(x,x,y,y),-36)
            put(g,self.p[v],12*(r-1))
        g[0]-=r*(r-1)
        self.append(g)
 def setup(self):
    super().setup()
    self.tensor('P','tP')
    self.rankconditions()
    if self.keep=='r':
        for t in ['','t']:
            self.tensor('R1',t+'P',mrk=1)
    if self.keep=='s':
        for t in ['','t']:
            self.tensor('R1',t+'P',mrk=1)
            self.tensor('R1',t+'R1',mrk=1)
 def verify(self,eq,blocks):
    self.setup()
    check(len(eq)==len(self.eq) and len(blocks)==len(self.ps),'counts')
    z=Counter()
    def add(t,d):
        check(type(d)==int,'integer coefficient')
        for i,v in t:z[i]+=v*d
    for m,r in zip(eq,self.eq):add(r,m)
    for W,(name,d,M)in zip(blocks,self.ps):
        for x in W:
            check(len(x)==d and all(type(q)==int for q in x),'row dimensions')
            for i,j,r in M:add(r,x[i]*x[j]*(1 if i==j else 2))
    c=z.pop(0,0);delta=sum(abs(x)for x in z.values())
    check(c+delta<0,'strict inequality')
    print(self.d,len(self.eq),'equations',len(self.ps),'Grams',sum(map(len,blocks)),'squares',c,delta)

if __name__=='__main__':
    for k in range(4,8):
        for l in range(k,8):
            if k+l>=13:continue
            file=Path(__file__).with_name('D%d%d.json.gz'%(k,l))
            tag,a,b=json.loads(gzip.decompress(file.read_bytes()))
            check(tag in ('','r','s'),'method')
            Double((k,l,25-k-l),3,tag).verify(a,b)
    print('PASS. Eight cases ruled out. The two larger sums are untested here.')
