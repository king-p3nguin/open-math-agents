"""Exact cubic certificates for a singlet sector of dimension 4 or 5.
Standard library. Shares the five-site row filters and pivot checks with parity.
"""
from itertools import combinations,product
from functools import cache
from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict
import gzip,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'parity'))
from check import Identity,terms,require,I

D=range(3)
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def trp(A,B):return sum(dot(x,y)for x,y in zip(A,B))
def mul(A,B):return [[dot(x,y) for y in zip(*B)]for x in A]
def vec(A,B):
    t=mul(A,B)
    return [t[i][j]-t[j][i] for i,j in [(1,2),(2,0),(0,1)]]
def basis():
    scalar=[[[int(i==j)for j in D]for i in D]]
    sym=[];skew=[]
    for a,b in combinations(D,2):
        x=[[0]*3 for _ in D];x[a][a]=1;x[b][b]=-1;sym.append((x,2))
        x=[[0]*3 for _ in D];x[a][b]=x[b][a]=1;sym.append((x,3))
        x=[[0]*3 for _ in D];x[a][b]=1;x[b][a]=-1;skew.append(x)
    return {0:scalar,3:[x for x,_ in sym],4:skew},sym
def factors():
    space,weights=basis()
    vals={}
    for i,j,k in product([3,4],[0,3,4],[3,4]):
        coeff=None
        for X,Y,Z in product(space[i],space[j],space[k]):
            a=trp(X,mul(Y,Z))
            b=sum(w*dot(vec(X,H),[dot(row,vec(Z,H))for row in Y])for H,w in weights)
            if a and coeff is None:coeff=F(b,a)
            require((coeff or 0)*a==b,'auxiliary identity')
        vals[i,j,k]=coeff or 0
    return vals
class Swap(Identity):
    def __init__(self,k):
        p=Path(__file__).with_name('k%d.json.gz'%k)
        super().__init__(32-k,json.loads(gzip.decompress(p.read_bytes())))
        self.k=k;self.d=25-k
        self.scale={0:32,1:k,2:self.d}
        self.test=factors()
    def add(self,f,a,b=I,c=I,h=0):
        x=[];dirs=[]
        for k,w in (a,b,c):
            if not w and k<=2:
                f*=F(self.scale[k],32)
                continue
            if k==0 or (k in (1,2) and w==1) or (k==4 and not w):return
            if k>2:dirs.append(k)
            x.append((k,w))
        if len(dirs)==1 or len(dirs)==2 and dirs[0]!=dirs[1]:return
        if (dirs.count(4)+h)%2:return
        if not x:self.sum[()]+=32*f
        else:self.sum[tuple(sorted(x))+(h,)]+=f
    def linear(self):
        v=F(1,3)
        for eq,c,noise in [
            ([(1,1,1)],self.k,False), ([(1,2,1)],0,False), ([(1,1,1)],0,True),
            ([(2,2,v),(3,3,3),(4,4,3)],self.d,False),
            ([(2,2,1),(4,4,6)],self.d,False),
            ([(2,2,v),(3,3,3),(4,4,3)],0,True)]:
            z=next(self.z);self.sum[()]-=c*z
            for a,b,u in eq:self.equality(z,a,b,u,noise)
        require(next(self.z,None)is None,'excess equality multipliers')
    def block(self,center,rows,l,j,f,vector):
        cf=terms(l,j,f)
        rows=[r for r in rows if (r[1],r[1])in cf]
        if not rows:return
        z=self.matrix(len(rows))
        for i,(a,u) in enumerate(rows):
            for r,(b,v) in enumerate(rows[:i+1]):
                c=z[i*(i+1)//2+r]*(2 if r!=i else 1)
                for w,h,p in cf.get((u,v),[]):
                    for k,g in center:
                        if k==0 and w:continue
                        t=self.test[a,k if k>2 else 0,b] if vector else 1
                        self.add(c*p*g*t,(a,u),(k,w),(b,v),h)
    def proof(self):
        self.linear()
        P=[(2,F(1,3)),(3,1),(4,1)]
        H=[(0,1),(1,-1),(2,-1)]
        R=[(0,1)]+[(k,-4*v)for k,v in P]
        sets=[(P,False,False),(H,False,True),(H+[(4,-2)],False,False),
              ([(2,F(2,3)),(3,-1),(4,1)],False,False),(R,True,False),
              ([(1,1)],False,True),([(0,1),(1,-4)],True,True)]
        rows=[I]+[(i,w)for i in range(1,5)for w in range([0,2,2,0,1][i],6)]
        for ii,(center,erased,scalar) in enumerate(sets+([(R,True,False)]if self.k==5 else [])):
            vector=(ii==7)
            rr=[[x for x in rows if x[0]<=2]]+[[x for x in rows if x[0]==j]for j in [3,4]] if scalar else [rows]
            if vector:rr=[[x for x in rows if x[0]>2]]
            for f in ([0,1]if erased else [-1]):
                n=4 if erased else 5
                for l in range(n+1):
                    for j in range((n-l)//2+1):
                        for g in rr:self.block(center,g,l,j,f,vector)
        self.finish('swap k=%s'%self.k)
if __name__=='__main__':
    for k in (4,5):Swap(k).proof()
    print('PASS. Among 4, 5 and 6 only 6 remains.')
