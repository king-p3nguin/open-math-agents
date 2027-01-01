"""Integer/rational dual verifier for the 13 + 12 parity sectors on five sites.

Only Python's standard library is needed. See proof.md for the necessary
conditions. The code never assumes an SDP solver's status or tolerances.
"""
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
                       ({e:1,(1,1,0,0):3,(0,1,1,0):3,b:3,t:6},5-int(f>=0)-l-2*j)]:
        for _ in range(count):
            q=defaultdict(int)
            for a,m in p.items():
                for z,v in poly.items():q[tuple(i+k for i,k in zip(a,z))]+=m*v
            p=q
    out=defaultdict(list)
    for (u,w,v,h),val in p.items():
        ab=(u+w-v-h)//2;bc=(v+w-u-h)//2;ca=(u+v-w-h)//2
        q=ab+bc+ca
        count=factorial(5)//prod(factorial(n)for n in [ab,bc,ca,h,5-q-h])*3**q*6**h
        if val:out[u,v].append((w,h,F(val,count)))
    return out

def axis(k):return (k-2)%4 if k>=2 else 0
def active(s):return tuple(range(2+4*s,6+4*s))
def label(s,k):return axis(k)if k in active(s)else 0
def phase(axes):
    i,j,k=axes
    if i^j^k:return None
    if 0 in axes:return 0
    return 1 if (i,j) in [(1,2),(2,3),(3,1)]else 3

class Identity:
    def __init__(self,m,weights):
        self.r=(13,12);self.m=m
        self.scale={0:32,1:m,2:13,6:12}
        self.sum=defaultdict(F)
        self.z=iter(weights[0]);self.blocks=iter(weights[1])
        self.nblocks=0;self.pivots=0
    def add(self,f,a,b=I,c=I,h=0,aux=0):
        if not f:return
        # The zeroth shells of I, M and the two auxiliary means are scalars.
        x=[];f=F(f)
        for k,w in (a,b,c):
            if k==0 and w:return
            if k in (2,6) and w==1:return
            if axis(k)==3 and not w:return
            if not w and k in self.scale:f*=F(self.scale[k],32)
            else:x.append((k,w))
        if not x:
            require(aux==0 and h==0,'invalid scalar phase')
            self.sum[()]+=32*f
            return
        seq=(a,b,c)
        for s in [0,1]:
            sign=phase(tuple(label(s,k) for k,w in seq))
            if sign is None:return
            aux+=sign
            if sign%2!=h%2 and sign%2 and h%2==0:return
        if aux%2:return
        if h%2 != int(all(axis(k)for k,w in seq)):return
        key=tuple(sorted((k-1 if axis(k)==2 else k,w) for k,w in x))+(h,)
        self.sum[key]+=(-f if aux%4 else f)
    def equality(self,z,left,right,c=1,noise=False):
        for w in range(6):self.add(z*c*((15-4*w)if noise else 1),(left,w),(right,w))
    def linear(self):
        for s,r in enumerate(self.r):
            a,x,y,d=active(s)
            for p in [(a,d),(x,y)]:
                z=next(self.z)
                for k in p:self.equality(z,k,k)
                self.sum[()]-=z*r
            z=next(self.z)
            for k in active(s):self.equality(z,k,k,noise=True)
            z=next(self.z);self.equality(z,1,a)
            if not s:self.sum[()]-=z*r
        z=next(self.z);self.equality(z,1,1);self.sum[()]-=z*self.m
        self.equality(next(self.z),2,6)
        require(next(self.z,None)is None,'excess equality multipliers')
    def matrix(self,n):
        z=next(self.blocks)
        positive(z,n);self.nblocks+=1;self.pivots+=n
        return z
    def block(self,s,name,l,j,f,rows,foreign=False):
        cf=terms(l,j,f)
        rows=[v for v in rows if (v[1],v[1]) in cf]
        if not rows:return
        z=self.matrix(len(rows))
        for i,(a,u) in enumerate(rows):
            for t,(b,v) in enumerate(rows[:i+1]):
                coeff=z[i*(i+1)//2+t]*(2 if i!=t else 1)
                for w,h,x in cf.get((u,v),[]):
                    for k,y in self.poly(s,name):
                        if k==0 and w:continue
                        if name=='C1' and w%2:continue
                        if foreign:
                            if axis(k):continue
                            ph=0
                        else:
                            ph=phase((axis(a),axis(k),axis(b)))
                            if ph is None:continue
                        self.add(coeff*x*y,(a,u),(k,w),(b,v),h,ph)
    @cache
    def poly(self,s,name):
        M=[(0,1),(1,-1)] if s else [(1,1)]
        if name=='M':return M
        if name=='D':return M+[(active(s)[k],-1) for k in (0,3)]
        if name=='R':return [(0,1)]+[(k,-2) for k in active(s)]
        if name=='P':return [(k,F(1,2))for k in active(s)]
        raise ValueError(name)
    def proof(self):
        self.linear()
        neutral=[I]+[(1,w)for w in range(1,6)]+[(k,w)for k in (2,6)for w in range(2,6)]
        def directional(s,t):return [(active(s)[t],w) for w in range(int(t==3),6)]
        for s in [0,1]:
            rows=sorted(neutral+sum((directional(s,t)for t in (1,2,3)),[]))
            for name in ['M','D','R','P']:
                for f in ([0,1] if name=='R' else [-1]):
                    n=4 if f>=0 else 5
                    for l in range(n+1):
                        for j in range((n-l)//2+1):
                            if name=='M':
                                self.block(s,name,l,j,f,neutral)
                                for t in (1,3):
                                    for u in (0,1):self.block(s,name,l,j,f,directional(u,t),True)
                            else:
                                self.block(s,name,l,j,f,rows)
                                for t in (1,3):self.block(s,name,l,j,f,directional(1-s,t),True)
        for s,d in enumerate((self.m,32-self.m)):
            z=self.matrix(1)[0];self.sum[()]+=z*(d-self.r[s])
            self.equality(z,active(s)[3],active(s)[3],-2)
        self.finish(self.m)
    def finish(self,case):
        require(next(self.blocks,None)is None,'excess dual blocks')
        constant=self.sum.pop(())
        cap=32768*sum(map(abs,self.sum.values()))
        print('m',case,'blocks',self.nblocks,'positive pivots',self.pivots,
              'variables',len(self.sum),'constant <=',constant.__ceil__(),'error <=',cap.__ceil__())
        require(constant+cap<0,'no strict contradiction')
class Split(Identity):
    """B=Q1+Q2 has label 6 and H=Q1-Q2 label 1. Average the interchange of the codes."""
    def __init__(self,sign,weights):
        super().__init__(20,weights)
        self.sign=sign
        self.scale[1]=0
    def add(self,f,a,b=I,c=I,h=0,aux=0):
        if any(k in (1,6) and w in (1,2,3) for k,w in (a,b,c)):return
        if sum(k==1 for k,w in (a,b,c))%2:return
        super().add(f,a,b,c,h,aux)
    def linear(self):
        for indices,val,noisy in [((2,5),13,False),((3,4),13,False),
                ((2,3,4,5),0,True),((1,),12,False),((6,),12,False)]:
            z=next(self.z)
            for i in indices:self.equality(z,i,i,noise=noisy)
            self.sum[()]-=z*val
        self.equality(next(self.z),6,2)
        z=next(self.z)
        for i in [1,6]:self.equality(z,i,i,noise=True)
        require(next(self.z,None)is None,'excess equality multipliers')
    @cache
    def poly(self,s,name):
        if name=='D':return [(0,1),(6,-1),(2,-1),(5,-1)]
        if name=='M':return [(0,1),(6,-1)]
        if name=='B':return [(6,1)]
        if name=='R1':return [(0,1),(1,-2),(6,-2)]
        if name=='Q1':return [(1,F(1,2)),(6,F(1,2))]
        if name=='C1':return [(0,1),(1,-1),(6,-1)]
        return super().poly(s,name)
    def proof(self):
        self.linear()
        rows=[I]+[(6,w)for w in (4,5)]+[(2,w)for w in range(2,6)]
        rows+= [(k,w)for k in (3,4,5)for w in range(int(k==5),6)]
        H=[(1,4),(1,5)]
        for name in ['P','D','M','B','R','R1','Q1','C1']:
            aux=name in ['P','D','R']
            groups=[rows,H] if aux else [[r for r in rows if not axis(r[0])]+H,
                [(3,w)for w in range(6)],[(5,w)for w in range(1,6)]]
            for f in ([0,1] if name in ('R','R1')else [-1]):
                n=4 if f>=0 else 5
                for l in range(n+1):
                    for j in range((n-l)//2+1):
                        for g in groups:self.block(0,name,l,j,f,g,not aux)
        z=self.matrix(1)[0]
        self.sum[()]+=z*7
        self.equality(z,5,5,-2)
        z=self.matrix(1)[0]
        # A counterexample to 7/2 < Tr(B_4^2) < 9/2 must satisfy one of the following.
        self.add(self.sign*z,(6,4),(6,4))
        self.sum[()]+=z*F(7 if self.sign<0 else -9,2)
        self.finish('20-' if self.sign<0 else '20+')

def read(m):
    return json.loads(gzip.decompress(Path(__file__).with_name('m%s.json.gz'%m).read_bytes()))
if __name__=='__main__':
    for m in range(13,20):Identity(m,read(m)).proof()
    for m,sign in [('20-',-1),('20+',1)]:Split(sign,read(m)).proof()
    print("PASS. m must be 20 and 7/2 < Tr(B_4^2) < 9/2.")
