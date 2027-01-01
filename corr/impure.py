"""Standard-library check for Bell outcomes of rank below five, allowing bias."""
from fractions import Fraction as F
from pathlib import Path
import sys,json,gzip
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from swap.verify import Swap,Identity,require,factors,I

class Bias(Swap):
    def __init__(self,d):
        path=Path(__file__).with_name('B%d.json.gz'%d)
        k=4 if d==21 else 0
        Identity.__init__(self,32-k,json.loads(gzip.decompress(path.read_bytes())))
        self.k=k;self.d=d
        self.scale={0:32,1:k,2:d}
        self.test=factors()
    def add(self,f,a,b=I,c=I,h=0):
        if not f:return
        x=[];dirs=[];f=F(f)
        for k,w in (a,b,c):
            if not w and k<=2:
                f*=F(self.scale[k],32)
                continue
            if not k or k==1 and not self.k:return
            if k>2:dirs.append(k)
            x.append((k,w))
        if len(dirs)==1 or len(dirs)==2 and dirs[0]!=dirs[1]:return
        if (dirs.count(4)+h)%2:return
        if not x:self.sum[()]+=32*f
        else:self.sum[tuple(sorted(x))+(h,)]+=f
    def run(self):
        def row(parts,c=0,g=0,noise=False):
            z=next(self.z);self.sum[()]-=c*z;self.sum['bias squared']-=g*z
            for a,b,f in parts:self.equality(z,a,b,f,noise)
        v=F(1,3);d=self.d
        if self.k:
            row([(1,1,1)],4)
            row([(1,2,1)])
        inn=[(2,2,v),(3,3,3),(4,4,3)]
        row(inn,d)
        row([(2,2,1),(4,4,6)],d,d)
        row(inn,0,5*d,True)
        for a,f in [((2,1),F(5*d*d,32)),((4,0),F(d*d,192))]:
            z=next(self.z);self.add(z,a,a);self.sum['bias squared']-=f*z
        require(next(self.z,None)is None,'extra multipliers')
        P=[(2,v),(3,1),(4,1)]
        H=[(0,F(10,9)),(2,-1)]+([(1,F(-10,9))]if self.k else [])
        R=[(0,F(10,9))]+[(i,-4*c)for i,c in P]
        Q=[(1,1)]
        tests=[P,H,H+[(4,-2)],[(2,2*v),(3,-1),(4,1)],R]+([Q]if self.k else [])+[R]
        rows=[I]+[(k,w)for k in range(1 if self.k else 2,5)for w in range(int(k<=2),6)]
        for i,p in enumerate(tests):
            vector=i==len(tests)-1
            groups=[rows]
            if p==H or p==Q:
                groups=[[r for r in rows if r[0]<=2]]+[[r for r in rows if r[0]==k]for k in (3,4)]
            if vector:groups=[[r for r in rows if r[0]>2]]
            for f in ([0,1] if p==R else [-1]):
                n=4 if p==R else 5
                for l in range(n+1):
                    for j in range((n-l)//2+1):
                        for g in groups:self.block(p,g,l,j,f,vector)
        self.finish('triplet d=%d, auxiliary rank %d'%(self.d,self.k))

if __name__=='__main__':
    for d in (22,21):Bias(d).run()
    print('PASS. Any Bell outcome on a rank-25 code has rank at least five.')
