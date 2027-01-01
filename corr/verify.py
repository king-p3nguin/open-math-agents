"""Exact infeasibility test for 21 pure code dimensions in a triplet."""
import sys,json,gzip
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from swap.verify import Identity,Swap,require,I,factors

class Triple(Swap):
    def __init__(self):
        p=Path(__file__).with_name('k-21.json.gz')
        Identity.__init__(self,32,json.loads(gzip.decompress(p.read_bytes())))
        self.k=0
        self.d=21
        self.scale={0:32,1:0,2:self.d}
        self.test=factors()
    def proof(self):
        v=F(1,3)
        for eq,c,noise in [
            ([(2,2,v),(3,3,3),(4,4,3)],self.d,False),
            ([(2,2,1),(4,4,6)],self.d,False),
            ([(2,2,v),(3,3,3),(4,4,3)],0,True)]:
            z=next(self.z)
            self.sum[()]-=c*z
            for a,b,u in eq:self.equality(z,a,b,u,noise)
        require(next(self.z,None)is None,'excess equality multipliers')
        P=[(2,v),(3,1),(4,1)]
        H=[(0,1),(2,-1)]
        R=[(0,1)]+[(k,-4*w)for k,w in P]
        rows=[I]+[(i,w)for i in range(2,5)for w in range([0,0,2,0,1][i],6)]
        for ii,center in enumerate([P,H,H+[(4,-2)],[(2,2*v),(3,-1),(4,1)],R,R]):
            rr=[rows]
            if ii==1:rr=[[x for x in rows if x[0]<=2]]+[[x for x in rows if x[0]==j]for j in [3,4]]
            if ii==5:rr=[[x for x in rows if x[0]>2]]
            for f in ([0,1]if ii>=4 else [-1]):
                n=4 if ii>=4 else 5
                for l in range(n+1):
                    for j in range((n-l)//2+1):
                        for g in rr:self.block(center,g,l,j,f,ii==5)
        self.finish('triplet only, d=21')
if __name__=='__main__':
    Triple().proof()
    print('PASS. A pure code supported in a triplet has dimension at most 20.')
