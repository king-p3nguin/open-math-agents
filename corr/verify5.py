"""Integer certificate using both parts of the code at a Bell outcome."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import gzip,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
sys.path.insert(0,str(Path(__file__).resolve().parent))
from swap.verify import Identity,terms,require,I,factors

# I,Q,T_E,S_E,A_E,R,T_D,S_D,A_D
kind=[0,0,0,3,4,0,0,3,4]
v=F(1,3)
E=[(2,v),(3,1),(4,1)]
D=[(6,v),(7,1),(8,1)]
class Test(Identity):
 def __init__(self):
    f=Path(__file__).with_name('k-five.json.gz')
    linear,self.times,skip,ps=json.loads(gzip.decompress(f.read_bytes()))
    require(skip==0,"unused data")
    super().__init__(27,[linear,ps])
    self.aux=factors()
 def add(self,f,a,b=I,c=I,h=0):
    if not f:return
    x=[];dirs=[];f=F(f)
    for k,w in (a,b,c):
        if not w and k<3:
            f*=F((32,5,20)[k],32)
            continue
        if k==0 or (k==2 and w==1) or (kind[k]==4 and not w):return
        if k==6 and w==1:k=5;f=-f
        if kind[k]:dirs.append(kind[k])
        x.append((k,w))
    if len(dirs)==1 or len(dirs)==2 and dirs[0]!=dirs[1]:return
    if (dirs.count(4)+h)%2:return
    if not x:self.sum[()]+=32*f
    else:self.sum[tuple(sorted(x))+(h,)]+=f
 def linear(self):
    def inn(a,b,f=1):return [(a,b,v*f),(a+1,b+1,3*f),(a+2,b+2,3*f)]
    def spin(a,b):return [(a,b,1),(a+2,b+2,6)]
    def row(parts,constant=0,trace=0,noise=False):
        z=next(self.z)
        self.sum[()]-=constant*z;self.add(-trace*z,(5,0))
        for a,b,k in parts:self.equality(z,a,b,k,noise)
    row([(1,1,1)],5)
    row([(1,2,1)])
    row([(1,5,1)],0,1)
    row(inn(2,2),20)
    row(spin(2,2),20)
    row(inn(2,2),noise=True)
    row(inn(2,6))
    row(spin(2,6))
    row(inn(2,6),noise=True)
    row(inn(6,6,-1)+[(5,5,1)],-5,2)
    row(spin(6,6)+inn(6,6,-1))
    row(inn(6,6)+[(5,5,-1)],noise=True)
    row([(5,0,1),(6,0,1)],5)
    require(next(self.z,None)is None,'excess multipliers')
    for u,a,b,z in self.times:
        require(0<=u<=5 and 0<=b<=a<=8 and type(z)==int,'scalar product')
        for k,c in ((5,1),(6,1),(0,F(-5,32))):
            self.add(c*z,(a,u),(k,0),(b,u))
 def block(self,center,rows,l,j,f,vector=1):
    cf=terms(l,j,f)
    rows=[r for r in rows if (r[1],r[1])in cf]
    if not rows:return
    z=self.matrix(len(rows))
    for i,(a,u) in enumerate(rows):
      for r,(b,t) in enumerate(rows[:i+1]):
        c=z[i*(i+1)//2+r]*(2 if r!=i else 1)
        for w,h,p in cf.get((u,t),[]):
            for k,g in center:
                if k==0 and w:continue
                m=self.aux[kind[a],kind[k],kind[b]] if vector==2 else 1
                self.add(c*p*g*m,(a,u),(k,w),(b,t),h)
 def run(self):
    self.linear()
    self.add(self.matrix(1)[0],(5,0))
    c=self.matrix(1)[0];self.sum[()]+=5*c;self.add(-c,(5,0))
    H=[(0,1),(1,-1),(2,-1)]
    Y=[(0,1),(2,-1),(5,-1),(6,-1)]
    L=[E,D,[(1,1)],[(5,1)],[(1,1),(5,-1)],H,Y,H+[(4,-2)],Y+[(4,-2),(8,-2)],
       [(2,2*v),(3,-1),(4,1)],[(6,2*v),(7,-1),(8,1)],
       [(0,1)]+[(a,-4*b)for a,b in E+D],[(0,1),(5,-4)]]
    rows=[I]+[(k,w)for k in range(1,9) for w in range([0,1,2,0,1,0,0,0,1][k],6) if (k,w)!=(6,1)]
    for i,A in enumerate(L):
        scalar=all(not kind[k]for k,z in A)
        groups=[[r for r in rows if kind[r[0]]==t]for t in (0,3,4)] if scalar else [rows]
        for f in ([0,1]if i>=11 else [-1]):
            n=5-int(f>=0)
            for l in range(n+1):
              for j in range((n-l)//2+1):
                for g in groups:self.block(A,g,l,j,f)
                if i==11:self.block(A,[r for r in rows if kind[r[0]]],l,j,f,2)
    self.finish('Bell rank 5')
if __name__=='__main__':
    Test().run()
    print('PASS. No Bell outcome has rank five on a pure rank-25 code.')
