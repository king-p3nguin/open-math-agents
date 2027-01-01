"""Exact exclusions for the splits 14+11, 15+10 and 16+9 on a support-three parity.
All coefficients in the separating inequalities are computed over Q.
"""
from itertools import permutations,combinations
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
import gzip,json

I=(0,0)
def require(p,msg):
    if not p:raise ArithmeticError(msg)

def positive(z,n):
    require(len(z)==n*(n+1)//2 and all(type(x)==int for x in z),'dual dimensions')
    a=[[z[max(i,j)*(max(i,j)+1)//2+min(i,j)] for j in range(n)] for i in range(n)]
    p=1
    for i in range(n):
        d=a[i][i]
        require(d>0,'nonpositive integer pivot')
        for j in range(i+1,n):
            for k in range(i+1,j+1):
                q,r=divmod(a[j][k]*d-a[j][i]*a[k][i],p)
                require(not r,'inexact pivot')
                a[j][k]=q
        p=d

# A local coefficient counts contributions to the weights of the two rows
# and the central factor, and to the number of all-different Pauli triples.
@cache
def terms(l,j,f):
    e=(0,0,0,0);b=(1,0,1,0);t=(1,1,1,1)
    p={b if f==1 else e:1}
    for poly,count in [({b:1,t:-1},l),({b:3,t:6,(1,2,1,0):-9},j),
                       ({e:1,(1,1,0,0):3,(0,1,1,0):3,b:3,t:6},4-int(f>=0)-l-2*j)]:
        for _ in range(count):
            q=defaultdict(int)
            for a,m in p.items():
                for z,v in poly.items():q[tuple(i+k for i,k in zip(a,z))]+=m*v
            p=q
    out=defaultdict(list)
    for (u,w,v,h),val in p.items():
        ab=(u+w-v-h)//2;bc=(v+w-u-h)//2;ca=(u+v-w-h)//2
        q=ab+bc+ca
        count=factorial(4)//prod(factorial(n)for n in [ab,bc,ca,h,4-q-h])*3**q*6**h
        if val:out[u,v].append((w,h,F(val,count)))
    return out

verts=range(4);sgns=(1,-1)
one=(0,0,0)
labs=[one]+list(product(sgns,verts,verts))
@cache
def rev(k):
    s,i,j=k
    return s,j,i
@cache
def charge(k):
    s,i,j=k
    return tuple(s*(int(i==r)-int(j==r))for r in verts)
@cache
def perm(k,p):
    s,i,j=k
    return (s,p[i],p[j]) if s else one
@cache
def rename(data):
    d={}
    def t(i):return d.setdefault(i,len(d))
    return tuple(((s,t(i),t(j))if s else one,w)for (s,i,j),w in data)
perms3=[(p,int(p in [(0,2,1),(2,1,0),(1,0,2)]))for p in permutations(range(3))]
@cache
def canon3(t,h):
    if any(sum(x)for x in zip(*(charge(k)for k,w in t))):return None,0
    a={}
    for s,b in enumerate([t,tuple((rev(k),w)for k,w in t)]):
        for p,e in perms3:
            x=rename(tuple(b[j]for j in p))
            u=(-1)**(h*(e+s))
            if a.setdefault(x,u)!=u:return None,0
    m=min(a)
    return m+(h,),a[m]

pattern={}
for a,b,c,d in product(range(5),repeat=4):
    if a+b+c+d<=4:
        pattern[a+b+d,a+c+d,b+c+d,d]=(4-a-b-c-d,a,b,c,d)
def allpatterns():return pattern.items()

def enumerate_blocks(n,f):
    for l in range(n+1):
        for j in range((n-l)//2+1):
            yield n,l,j,f

class Tetra:
 def __init__(self,d):
    self.sizes={1:d,-1:25-d}
    self.index={('constant',):0}
    self.eq=[];self.keys=set();self.psd=[]
 @cache
 def moment(self,A,B,C,d):
    if (A[1],B[1],C[1],d)not in pattern:return 0,0

    t=[];f=F(1)
    for (s,i,j),w in (A,B,C):
        if not s:
            if w:return 0,0
        elif i==j and not w:f*=F(self.sizes[s],16)
        else:t.append(((s,i,j),w))
    if not t:return 0,16*f
    x,q=canon3(tuple(t+[(one,0)]*(3-len(t))),d)
    if not q:return 0,0
    return self.index.setdefault(x,len(self.index)),q*f
 def fix(self,row):
    if not row:return
    v={j:x for j,x in row.items() if x}
    if not v:return
    f=v[min(v)]
    k=tuple(sorted((j,x/f)for j,x in v.items()))
    if k in self.keys:return
    self.keys.add(k);self.eq.append(v)
 def traceeq(self):
    # UU^* matrix units, mixed off-diagonal annihilation, KL.
    for s in sgns:
        for kind in range(5):
            for i,j in ((0,0),(0,1)):
                if i==j:choices=[one]+[(t,h,h)for t in sgns for h in verts]
                else:choices=[(s,j,i),(-s,i,j)]
                if kind==0:groups=[[(a,a)]for a in verts]
                elif kind==1:groups=[[(a,b),(b,a)]for a,b in combinations(verts,2)]
                else:groups=[[(a,a)for a in verts]]
                if kind==1:
                    if s==-1:continue
                    choices=labs
                for group in groups:
                  for C in choices:
                    for w in (range(5)if C!=one else [0]):
                        g=defaultdict(F)
                        if kind==0:
                            t,f=self.moment(((s,i,j),w),(one,0),(C,w),0)
                            g[t]-=f
                        for a,b in group:
                            A=(s,i,a);B=(s if kind!=1 else -s,b,j)
                            for (u,v,c,d),(ee,m,p,q,h)in allpatterns():
                                if c!=w:continue
                                y,x=self.moment((A,u),(B,v),(C,w),d)
                                if not x:continue
                                if kind==2:x*=3-u
                                if kind==3:x*=3-v
                                if kind==4:x*=ee-F(m,3)
                                g[y]+=x
                        self.fix(g)
    # Single-site trace and erasure equalities.
    for s in sgns:
        g=defaultdict(F)
        for i,j in product(verts,repeat=2):
            for w in range(5):
                a,b=self.moment(((s,i,j),w),(one,0),((s,j,i),w),0)
                g[a]+=b*(3-w)
        self.fix(g)
        g=defaultdict(F)
        for i,j in product(verts,repeat=2):
            a,b=self.moment(((s,i,i),1),(one,0),((s,j,j),1),0)
            g[a]+=b
        self.fix(g)

 def center(self,s,name,i,j):
    o=int(i==j)
    if name=='P':return [((s,i,j),1)]
    if name=='D':return [(one,o),((s,i,i),-o)]

    if name=='R':return [(one,o),((s,i,j),-1)]
    raise ArithmeticError('center')
 def symmetry(self,name):
    if name=='D':return [t for t in permutations(verts)if t[0]==0]
    return list(permutations(verts))
 def rows0(self,s,name):
    n=1 if name=='D' else 4
    rows=defaultdict(list)
    for i,A in product(range(n),labs):
        k=tuple(u-s*int(j==i)for j,u in enumerate(charge(A)))
        rows[k].append((i,A))
    used=set()
    for k,t in rows.items():
        if k in used:continue
        if max(k)>0:continue
        for g in self.symmetry(name):used.add(tuple(k[i]for i in g))
        yield k,t
 def getblock(self,s,tag,k,g,t):
    cf=terms(*t[1:])
    rows=[(i,a,w)for i,a in g for w in range(5)if (w,w)in cf and (not a[0]and not w or a[0]and (w or a[1]!=a[2]))]
    if not rows:return
    raw={}
    for u,(i,a,p)in enumerate(rows):
      for v,(j,b,q)in enumerate(rows[:u+1]):
        z=defaultdict(F)
        for w,d,r in cf.get((p,q),()):
            for c,f in self.center(s,tag,i,j):
                if not f:continue
                h,x=self.moment((rev(a),p),(c,w),(b,q),d)
                if x:z[h]+=x*r*f
        raw[u,v]=z
    self.psd.append((s,(tag,k,t),rows,raw))
 def constraints(self):
    self.traceeq()
    for tag in 'PDR':
        for s in sgns:
            for k,g in self.rows0(s,tag):
                for f in ([0,1]if tag=='R'else [-1]):
                    for t in enumerate_blocks(3 if f>=0 else 4,f):
                        self.getblock(s,tag,k,g,t)
class Compressed(Tetra):
 def filters(self,tag,k):
    group=[g for g in self.symmetry(tag)if tuple(k[i]for i in g)==k]
    gr=set(verts);part=[]
    while gr:
        i=min(gr)
        U=sorted({t[i] for t in group});gr-=set(U);part.append(U)
    def base(row):
        i,a,w=row
        return {(g[i],perm(a,g),w)for g in group}
    def f(rows):
        orb=[];use=set();ix={r:i for i,r in enumerate(rows)}
        for i,r in enumerate(rows):
            if i in use:continue
            tags=sorted(ix[t]for t in base(r))
            use.update(tags)
            orb.append([(j,1)for j in tags])
        yield orb
        for U in part:
            if len(U)==1:continue
            g=list(verts);x,y=U[:2];g[x],g[y]=y,x;g=tuple(g)
            require(g in group,'permutation')
            v=[]
            for j,(i,a,w) in enumerate(rows):
                t=ix[g[i],perm(a,g),w]
                if t>j:v.append([(j,1),(t,-1)])
            if v:yield v
    return f
 def getblock(self,s,tag,k,g,t):
    n=len(self.psd)
    super().getblock(s,tag,k,g,t)
    if len(self.psd)==n:return
    p,q,r,x=self.psd.pop()
    for id0,W in enumerate(self.filters(tag,k)(r)):
        R={}
        for i,u in enumerate(W):
            for j,v in enumerate(W[:i+1]):
                h=defaultdict(F)
                for a,c in u:
                    for b,d in v:
                        for z,f in x[max(a,b),min(a,b)].items():
                            h[z]+=c*d*f
                R[i,j]={z:a for z,a in h.items() if a}
        self.psd.append((p,(q,id0),W,R))

def verify(d):
    c=Compressed(d)
    c.constraints()
    e,z=json.loads(gzip.decompress(Path(__file__).with_name('d%d.json.gz'%d).read_bytes()))
    require(len(e)==len(c.eq)and len(z)==len(c.psd),'dimensions')
    total=defaultdict(F)
    def collect(mult,row):
        require(type(mult)==int,'integer coefficient')
        for i,x in row.items():total[i]+=x*mult
    for m,row in zip(e,c.eq):collect(m,row)
    size=0
    for p,(_,_,rows,M)in zip(z,c.psd):
        n=len(rows);size+=n
        positive(p,n)
        for (i,j),row in M.items():collect(p[i*(i+1)//2+j]*(1+(i!=j)),row)
    require(all(type(x) in (int,F) for x in total.values()),'exact arithmetic')
    res=256*sum(abs(x)for i,x in total.items()if i)
    bound=total[0]+res
    require(bound<0,'inconclusive separation '+str(float(bound)))
    print('d =',d,'equalities',len(e),'positive blocks',len(z),'positive pivots',size,
          'constant',total[0],'error at most',res,'result NEGATIVE')
if __name__=='__main__':
    for d in (14,15,16):verify(d)
