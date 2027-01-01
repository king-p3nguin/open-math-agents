"""Exact nonzero residual for a 25-plane. Standard library, integer arithmetic.
An entry of a matrix over the Gaussian integers is a pair (real, imaginary).
"""
from pathlib import Path
import json,sys
def require(cond,msg):
    if not cond:raise ValueError(msg)
def star(x):
    a,b=x
    return a,-b
def mul(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c
def tr(A):return sum(row[i][0] for i,row in enumerate(A)),sum(row[i][1] for i,row in enumerate(A))
def mm(A,B):
    def dot(x,y):
        u=v=0
        for (a,b),(c,d) in zip(x,y):
            u+=a*c-b*d;v+=a*d+b*c
        return u,v
    BT=list(zip(*B))
    return [[dot(row,col)for col in BT]for row in A]
def eye(n,d=1):return [[(d*int(i==j),0) for j in range(n)] for i in range(n)]
def adjugate(A):
    n=len(A)
    H=[list(row)+v for row,v in zip(A,eye(n))]
    p=1
    for i in range(n):
        row=H[i];d,e=row[i]
        require(e==0 and d>0,'Gram pivot is not positive')
        for j,v in enumerate(H):
            if j==i:continue
            x,y=v[i]
            for k,((a,b),(r,s))in enumerate(zip(v,row)):
                u,m=divmod(a*d-x*r+y*s,p)
                w,l=divmod(b*d-y*r-x*s,p)
                require(m==0 and l==0,'inexact division')
                v[k]=(u,w)
        p=d
    D=[row[n:] for row in H]
    require(mm(A,D)==eye(n,d),'inverse test failed')
    return d,D
def one(F,i,t):
    # X xor-flips a bit, Z reads parity, Y = i X Z
    out=[]
    for k in range(128):
        v=F[k^(1<<i)] if t!='Z' else F[k]
        s=1-2*((k>>i)&1)
        if t=='Z':v=[(s*x,s*y) for x,y in v]
        if t=='Y':v=[(s*y,-s*x) for x,y in v]
        out.append(v)
    return out
def compute(rows):
    k=25
    require(len(rows)==128 and all(len(row)==50 and all(type(x)==int for x in row)for row in rows),'invalid frame')
    F=[list(zip(r[::2],r[1::2])) for r in rows]
    H=[[star(z)for z in col]for col in zip(*F)]
    d,D=adjugate(mm(H,F))
    # P=F(D/d)H is an orthogonal projector of rank 25
    tot=0
    for i in range(7):
        for t in 'XYZ':
            B=mm(D,mm(H,one(F,i,t)))
            # Tr(B^2), with B not necessarily Hermitian
            a,b=tr(B);u=v=0
            for l,row in enumerate(B):
                for j,x in enumerate(row):
                    z,w=mul(x,B[j][l]);u+=z;v+=w
            require(b==v==0 and k*u>=a*a,'invalid squared norm')
            tot+=k*u-a*a
    return tot,k*d*d
def main():
    path=Path(__file__).with_name('frame25.json')
    a,b=compute(json.loads(path.read_text()))
    num=a*10**14//b
    print('Dimension 25, orthogonal projector, 21 Pauli compressions')
    print('F between %d/10^14 and %d/10^14'%(num,num+1))
    require(2469441142306*b<10**12*a<2469441142308*b,'out of range')
    print('Verified 2.469441142306 < F < 2.469441142308. This is not a code.')
if __name__=='__main__':main()
