"""A rank-21 pure example in the charge-two space, plus all exact Gram tests."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify import Double,check,U,w
from fractions import Fraction as F
from itertools import combinations

def control():
    # Symmetric complementary pairs of weights two and five.
    rows=[{x,127^x}for x in U if w(x)==2]
    check(len(rows)==21,'charge-two dimension')
    for a in rows:
        check({w(x)%3 for x in a}=={2},'charge')
        for b in rows:
            for i in range(7):
                bit=1<<i
                check(not any(x^bit in b for x in a),'X or Y')
                check(sum(1-2*int(bool(x&bit))for x in a&b)==0,'Z')
    model=Double((0,0,21),3,'s')
    model.setup()
    x=[0]*len(model.index)
    # Values scaled by four. Averaging kills only the unbalanced terms.
    for key,j in model.index.items():
        if j==0:x[j]=4
        elif key[0]=='diag':x[j]=2*int(key[1]in(2,5))
        else:
            a,b,c,e,f=key
            if e+f==0:x[j]=int(a+b in (2,5) and a+c in (2,5))
            elif e+f==7:x[j]=int(e==2 and f==5)
    def value(row):return sum(x[j]*h for j,h in row)
    check(not any(value(t)for t in model.eq),'equation')
    for tag,n,M in model.ps:
        H=[[F(0)for i in range(n)]for j in range(n)]
        for i,j,r in M:H[i][j]=H[j][i]=F(value(r))
        for i in range(n):
            d=H[i][i];check(d>=0,'negative diagonal')
            if not d:check(not any(H[i][i:]),'zero pivot');continue
            for j in range(i+1,n):
                for k in range(i+1,n):H[j][k]-=H[j][i]*H[i][k]/d
    print('PASS. Direct rank-21 pure control.',len(model.eq),'equations and',len(model.ps),'Grams.')
if __name__=='__main__':control()
