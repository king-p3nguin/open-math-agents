"""Rational verification at a rank-five Bell contraction, including nonzero means."""
from pathlib import Path
import sys, gzip,json
from itertools import product
from functools import cache
from fractions import Fraction as F
from collections import defaultdict
from math import prod,factorial
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from swap.verify import factors,terms
from involutions.check import positive

I=[(0,1)];Q=[(1,1)];R=[(5,1)]
E=[(2,F(1,3)),(3,1),(4,1)]
D=[(6,F(1,3)),(7,1),(8,1)]
W=[(2,F(2,3)),(3,-1),(4,1)]
V=[(6,F(2,3)),(7,-1),(8,1)]
J=(0,0)
r='bias2'
def kind(i):return (0,0,0,3,4,0,0,3,4)[i%10]
def mark(A):return [(i+10,t) for i,t in A]
def shells(n):
    for a,b,c,h in product(range(n+1),repeat=4):
        if a+b+c+h<=n:
            yield (a+b+h,a+c+h,b+c+h,h),(n-a-b-c-h,a,b,c,h)
PAT=dict(shells(5))
@cache
def scalar(y):
    v=F(1);t=[]
    for k,b in y:
        if k==0 and b:return (),0
        if not b and k<3:v*=F([32,5,20][k],32)
        elif k==8 and not b:v/=4;t.append((4,b))
        else:t.append((k,b))
    return tuple(t),v
@cache
def mom(y,h):
    x,v=scalar(y)
    if not v:return (),0
    z=[kind(k) for k,w in x if kind(k)]
    if len(z)==1 or len(z)==2 and z[0]!=z[1] or (z.count(4)+h)%2:return (),0
    if not len(x):return (),32*v
    return tuple(sorted(x))+(h,),v

def fresh():return defaultdict(F)
def addrow(g,f,a,b=J,c=J,h=0):
    if f:
        j,u=mom((a,b,c),h)
        if u:g[j]+=f*u

@cache
def filt(l,j):
    # Count the four-site patterns anew.
    e=(0,0,0,0);t=(1,1,1,1);b=(1,0,1,0)
    p={e:1}
    for rule,n in [({b:1,t:-1},l),({b:3,t:6,(1,2,1,0):-9},j),
         ({e:1,(1,1,0,0):3,(0,1,1,0):3,b:3,t:6},4-l-2*j)]:
        for _ in range(n):
            q=defaultdict(int)
            for u,x in p.items():
                for v,y in rule.items():q[tuple(a+c for a,c in zip(u,v))]+=x*y
            p=q
    out=defaultdict(list)
    for t,(h,a,b,c,d)in shells(4):
        m=24//prod(factorial(z) for z in (h,a,b,c,d))*3**(a+b+c)*6**d
        if p.get(t,0):out[t[0],t[2]].append((t[1],d,F(p[t],m)))
    return out

class Form:
 def __init__(self,lo,hi,marked):
    self.lo=F(lo,1000);self.hi=F(hi,1000);self.marked=marked
    self.aux=factors()
    self.eq=[];self.cap=[]
 def take(self,g,cap=False):
    q={k:v for k,v in g.items()if v}
    if q:(self.cap if cap else self.eq).append(q)
 @cache
 def mterms(self,y,h):
    if any(i==0 and l for i,l in y):return ()
    p,a,b,c,t=PAT[tuple(l for i,l in y)+(h,)]
    if p==0:raise ValueError('not on four sites')
    modes=[i//10 for i,l in y]
    g=fresh()
    if not any(modes):
        addrow(g,F(p,5),*y,h);return tuple(g.items())
    if modes.count(2)==2 and 0 in modes:
        z=modes.index(0)
        w=tuple((i%10,l+int(i>=20))for i,l in y)
        addrow(g,F((c,b,a)[z]+1,5),*w,h)
        sub=tuple((i-10 if i>=20 else i,l)for i,l in y)
        for k,q in self.mterms(sub,h):g[k]-=q
        return tuple(g.items())
    for j,(i,l)in enumerate(y):
        if (i,l)!=(16,0):continue
        for k,v in ((15,-1),(12,F(1,4))):
            Y=list(y);Y[j]=k,0
            for key,x in self.mterms(tuple(Y),h):g[key]+=v*x
        return tuple(g.items())
    j,v=mom(y,h)
    if not v:return ()
    if j==((12,0),0):return ((r,v*20/self.hi),)
    return ((('m',*j),v),)
 def ma(self,g,v,a,b,c,h=0):
    if v:
        for k,x in self.mterms((a,b,c),h):
            if x:g[k]+=x*v
 def linear(self):
    lo=self.lo;hi=self.hi
    def pair(a,b,f=1):return [(a,b,F(f,3)),(a+1,b+1,3*f),(a+2,b+2,3*f)]
    def spin(a,b):return [(a,b,1),(a+2,b+2,6)]
    def row(terms,y=0,t=0,u=0,noise=False,extra=False):
        g=fresh();g[()]-=y;g[r]-=u
        addrow(g,-t,(5,0))
        for a,b,h in terms:
            for j in range(6):addrow(g,h*((15-4*j)if noise else 1),(a,j),(b,j))
        if extra:addrow(g,F(64,20),(2,1),(5,1))
        self.take(g)
    row([(1,1,1)],5)
    row([(1,2,1)])
    row([(1,5,1)],t=1)
    row(pair(2,2),20)
    row(spin(2,2),20,u=20)
    row(pair(2,2),u=100,noise=True)
    row(pair(2,6))
    row(spin(2,6))
    row(pair(2,6),noise=True)
    row(pair(6,6,-1)+[(5,5,1)],-5,2)
    row(spin(6,6)+pair(6,6,-1),u=5)
    row(pair(6,6)+[(5,5,-1)],noise=True,u=25,extra=True)
    row([(5,0,1),(6,0,1)],5)
    for w in range(6):
        for a in range(9):
          for b in range(a+1):
            g=fresh()
            for j,v in [(5,1),(6,1),(0,F(-5,32))]:
                addrow(g,v,(a,w),(j,0),(b,w))
            self.take(g)
    for v in (1,-1):
        g=fresh();addrow(g,v,(5,0))
        if v<0:g[()]+=5
        self.take(g,True)
    g=fresh();g[()]-=5
    for j in range(6):addrow(g,-3,(5,j),(5,j))
    addrow(g,3,(5,0))
    for m,f in [(R,1),(D,3)]:
      for i,j,l,h in PAT:
        for (a,t),(b,u),(c,v) in product(m,repeat=3):addrow(g,f*t*u*v,(a,i),(b,j),(c,l),h)
    self.take(g)
    self.take({():-lo**2,r:1},True);self.take({():hi**2,r:-1},True)
    for a,w,u in [(2,1,F(2000,32)),(4,0,F(400,192))]:
        g=fresh();g[r]-=u;addrow(g,1,(a,w),(a,w));self.take(g)
    for i,j,l,h in PAT:
        if j!=1:continue
        for a,b in product(range(9),repeat=2):
            g=fresh()
            for k,s in [(5,1),(6,1),(2,F(-1,4))]:addrow(g,s,(a,i),(k,1),(b,l),h)
            self.take(g)
    if self.marked:self.markeq()
    self.more()
 def markrows(self):
    x=[];y=[]
    for i in range(9):
      for w in range(5):
        if (not i and not w) or (i in (1,2)and w) or i>2:x.append((i,w))
        if i:y.append((i+20,w))
        if i and (i,w)!=(6,0):x.append((i+10,w))
    return x,y
 def markeq(self):
    b=self.hi
    for V0 in (E,D,mark(D)):
      for i,l in self.markrows()[0]:
        g=fresh()
        for (k,y),(p,z) in product(E,V0):
            for w,u,v,h in PAT:
                if l==v and PAT[w,u,v,h][0]:self.ma(g,y*z,(k,w),(p,u),(i,l),h)
        if V0==E:
            for k,y in E:
                self.ma(g,-F(1,4)*y,(k,l),J,(i,l))
                self.ma(g,-b*y/4,(k+10,l),J,(i,l))
        self.take(g)
    for A,B,v in [(E,mark(E),10/b),(mark(E),mark(E),5/b**2),
                  (mark(E),D,0),(mark(E),mark(D),0)]:
        g=fresh();g[r]-=v
        for (i,x),(j,y)in product(A,B):
            for u in range(5):self.ma(g,3*x*y,(i,u),J,(j,u))
        self.take(g,A==B)
        if A==B:
            f=fresh();f[r]+=v*b*b
            for j,t in g.items():f[j]-=t
            self.take(f,True)
 def more(self):
    def op(terms):
        for w,c in product(range(6),range(9)):
            g=fresh()
            for X,Y,f in terms:
              for i,j,u,h in PAT:
                if w!=u:continue
                for (a,x),(b,y) in product(X,Y):
                    z=f*(x(i)if callable(x)else x)*(y(j)if callable(y)else y)
                    addrow(g,z,(a,i),(b,j),(c,u),h)
            self.take(g)
    def phi(P):return [(a,lambda w,y=y:(20-4*w)*y)for a,y in P]
    for X,Y,Z in [(Q,Q,Q),(Q,R,R),(E,Q,[]),(E,R,[]),(E,E,E),(E,D,[]),(E,V,[]),(D,W,[]),(E,phi(D),[]),(D,phi(E),[])]:
        op([(X,Y,1),(Z,I,-1)])
    op([(E,phi(E),1),(E,I,-5),(E,[(2,lambda w:F(32,20)if w==1 else 0)],-1)])
    U=[(4,lambda w:F(64,20)if w==0 else 0)]
    op([(E,W,1),(E,U,-1)])
    op([(D,V,1),(D,U,-1)])
    a,b=self.lo,self.hi
    g=fresh();g[()]+=5*(a+b-a*b);g[r]-=5;addrow(g,-a-b,(5,0));self.take(g,True)
    g=fresh();addrow(g,a+b-a*b,(5,0))
    addrow(g,-F(32*192,400),(4,0),(4,0),(5,0))
    for i in range(6):addrow(g,-a-b,(5,i),(5,i))
    self.take(g,True)
 def block(self,p,rows,l,j,f,v=False,mark=False):
    cf=filt(l,j) if mark else terms(l,j,f)
    rr=[(x,u)for x,u in rows if (u,u) in cf]
    if not rr:return
    q=self.get(len(rr))
    for i,(x,u) in enumerate(rr):
      for a,(y,w) in enumerate(rr[:i+1]):
        mult=q[i*(i+1)//2+a]*(2 if a<i else 1)
        for b,h,t in cf.get((u,w),()):
            for k,z in p:
                if not k and b:continue
                r=self.aux[kind(x),kind(k),kind(y)]if v else 1
                if r and mult:
                    (self.ma if mark else addrow)(self.total,mult*t*z*r,(x,u),(k,b),(y,w),h)
 def std(self):
    a,b=self.lo,self.hi
    H=[(0,1+b),(1,-1-b),(2,-1)]
    Y=[(0,1+b),(2,-1),(5,-1),(6,-1)]
    centers=[E,D,Q,R,[(1,1-a),(5,-1)],H,Y,H+[(4,-2)],Y+[(4,-2),(8,-2)],
          W,V,[(0,1+b)]+[(j,-4*z) for j,z in E+D],[(0,1+b),(5,-4)]]
    rows=[J]+[(i,u) for i in range(1,9)for u in range(int(i<3),6)]
    for i,p in enumerate(centers):
        sc=all(not kind(k) for k,y in p)
        sets=[[x for x in rows if kind(x[0])==r]for r in (0,3,4)] if sc else [rows]
        for flag in ([0,1]if i>=11 else [-1]):
            n=5-int(flag>=0)
            for l in range(n+1):
              for j in range((n-l)//2+1):
                for rr in sets:self.block(p,rr,l,j,flag)
                if i==11:self.block(p,[x for x in rows if kind(x[0])],l,j,flag,True)
 def full(self):
    a,b=self.lo,self.hi
    centers=[]
    for p in (E+D,R):
        centers.append([(0,1-a*a)]+[(i,-4*t)for i,t in p]+[(i+10,4*b*t)for i,t in p])
    for p in (E,D,R):
        for s in (-1,1):centers.append(p+[(i+10,z*s)for i,z in p])
    for i,p in enumerate(centers):
      sc=all(not kind(k)for k,z in p)
      for l in range(5):
        for j in range((4-l)//2+1):
          for rows in self.markrows():
            if sc:
                for h in (0,3,4):self.block(p,[q for q in rows if kind(q[0])==h],l,j,None,False,True)
            else:
                self.block(p,rows,l,j,None,False,True)
                if i==0:self.block(p,[q for q in rows if kind(q[0])],l,j,None,True,True)
 def get(self,n):
    x=next(self.data)
    positive(n,x)
    self.pivots+=n
    return x
 def check(self,file):
    self.linear()
    z,m=json.loads(gzip.decompress(Path(__file__).with_name(file+'.json.gz').read_bytes()))
    if len(z)!=len(self.eq) or any(type(t)!=int for t in z):raise ArithmeticError('multiplier count')
    self.data=iter(m);self.pivots=0;self.total=fresh()
    for q,x in list(zip(self.eq,z))+[(q,self.get(1)[0])for q in self.cap]:
        if x:
            for j,t in q.items():self.total[j]+=t*x
    self.std()
    if self.marked:self.full()
    if next(self.data,None) is not None:raise ArithmeticError('excess data')
    c=self.total.pop(())
    er=32768*sum(map(abs,self.total.values()))
    print(self.lo,self.hi,'marked',self.marked,'pivots',self.pivots,'constant <=',c//1+1,'error <=',er//1+1,flush=True)
    if c+er>=0:raise ArithmeticError('insufficient separation')
    self.mterms.cache_clear()
    mom.cache_clear()
    scalar.cache_clear()

if __name__=='__main__':
    for file in sys.argv[1:] or ['marked-0-35','strong-35-55','strong-55-85','strong-85-111']:
        name,lo,hi=file.split('-')
        Form(int(lo),int(hi),name=='marked').check(file)
