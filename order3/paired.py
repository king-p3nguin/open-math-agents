"""Quantitative test for the complementary row pairs on sector two."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cubic import Case,Counter,gzip,json,check
from fractions import Fraction

class Paired(Case):
 def layers(self):
    super().layers()
    self.row=len(self.eq)
    x,y=3,124
    self.append(Counter({self.z(x,x,y,y):1,self.z(x,y,y,x):-1}))
    check(len(self.eq)==1+self.row,'extra row')
 def verify(self,eq,grams):
    self.certify(eq,grams)
    c=eq[self.row]
    check(c<0,'determinant sign')
    # Let L be the recomputed bound without the extra equation.
    # Its quadratic forms give L>=0, and L + c*D <= total/8.
    f=Fraction(self.total,8*c)
    print('mean determinant bound',f,float(f))
    print('noncollinear pairs at least',-(-189*f//1))

if __name__=='__main__':
    file=Path(__file__).with_name('P77.json.gz')
    Paired((7,7,11)).verify(*json.loads(gzip.decompress(file.read_bytes())))
    print('PASS.')
