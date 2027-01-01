"""Exact degree-four contractions for a binary ((5,6,2)) code.
See proof.md. This file only uses the Python standard library.
"""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import cache,reduce
from itertools import product,permutations,combinations,combinations_with_replacement as cwr
from math import gcd,prod,factorial
class Gaussian:
    __slots__=('real','imag')
    def __init__(self,a,b):
        self.real=a
        self.imag=b
    def __mul__(self,b):
        return Gaussian(self.real*b.real-self.imag*b.imag,
                        self.imag*b.real+self.real*b.imag)
    __rmul__=__mul__
    def __add__(self,b):
        return Gaussian(self.real+b.real,self.imag+b.imag)
    __radd__=__add__
    def __neg__(self):return Gaussian(-self.real,-self.imag)
    def __eq__(self,b):return self.real==b.real and self.imag==b.imag
    def __bool__(self):return bool(self.real or self.imag)

J=Gaussian(0,1)

def check(ok,msg):
    if not ok:raise ArithmeticError(msg)
I=range(4)
P=tuple(combinations(I,2))
L=((0,1,2,3),(0,2,1,3),(0,3,1,2))
def sign(t):return (-1)**sum(a>b for a,b in combinations(t,2))
@cache
def basis(t):
    # Independent invariant tensors on four local Pauli indices.
    nz=[j for j in I if t[j]]
    if not nz:return {0:1}
    if len(nz)==2 and t[nz[0]]==t[nz[1]]:return {1+P.index(tuple(nz)):1}
    if len(nz)==3 and len(set(t))==4:return {7+t.index(0):sign([t[k]for k in nz])}
    if len(nz)==4:return {11+i:1 for i,(a,b,c,d)in enumerate(L)if t[a]==t[b] and t[c]==t[d]}
    return {}
tuples=list(product(I,repeat=4))
units=[next(t for t in tuples if basis(t)=={i:1})for i in range(14)]
def expand(fun):
    a=[fun(t)for t in units]
    for t in tuples:
        check(fun(t)==sum(a[k]*v for k,v in basis(t).items()),'invariant expansion')
    return {k:v for k,v in enumerate(a)if v}

@cache
def permute(pi):
    return [next(iter(basis(tuple(t[j]for j in pi)).items()))for t in units]

def variables():
    r={};labels=[]
    for key in cwr(range(14),5):
        if key in r:continue
        w=[sum(bool(units[k][i])for k in key)for i in I]
        if sum(w)%2 or set(w)-{0,4,5}:continue
        sig={};valid=True
        for pi in permutations(I):
            move=permute(pi)
            a,b=zip(*(move[k]for k in key))
            s=prod(b)
            if sig.setdefault(tuple(sorted(a)),s)!=s:valid=False
        if valid:
            for a,b in sig.items():r[a]=len(labels),b
            labels.append(key)
    return r,labels
rep,labels=variables()
n=len(labels)
def add(row,key,v):
    j,s=rep.get(tuple(sorted(key)),(0,0));row[j]+=s*v

def vector(polys):
    z=[0]*n
    for term in product(*(p.items()for p in polys)):
        key,coeff=zip(*term)
        add(z,key,prod(coeff))
    return z
def re(z):
    # Taking the real part of each identity is sufficient.
    check(all(type(x.real)==int and type(x.imag)==int for x in z),'integer arithmetic')
    return [int(x.real) for x in z]
def scale(k,z):return [k*x for x in z]
def plus(*v):return [sum(i)for i in zip(*v)]
def act(t,x):
    y=tuple(b^int(a in (1,2))for a,b in zip(t,x))
    phase=(1,J,-1,-J)[(sum(a==2 for a in t)+2*sum(b for a,b in zip(t,x)if a in (2,3)))%4]
    return y,phase
def tau(t):
    if t[0]^t[1]^t[2]^t[3]:return 0
    v=[x for x in t if x]
    if len(v)==3:return J*sign(v)
    return -1 if len(v)==4 and v[0]==v[2]!=v[1]else 1
def trans(k,mode):
    def weight(t):
        p,q,c,d=t
        if mode=='erased'and p:return 0
        a=sum(tau((p,e,q,b))*basis((e,b,c,d)).get(k,0) for e,b in product(I,repeat=2))
        return -a if mode=='spin' and q else a
    return expand(weight)

def identities():
    off=[k for k,t in enumerate(units)if t[0]==0];on=[k for k,t in enumerate(units)if t[0]]
    base=[trans(i,'plain')for i in range(14)]
    flipped=[trans(i,'spin')for i in range(14)]
    hole={i:trans(i,'erased')for i in off}
    for w in cwr(off,5):
        y=scale(3,vector([base[k]for k in w]));add(y,w,-16);yield re(y)
        yield re(vector([flipped[k] for k in w]))
    for w in cwr(off,4):
        for k in on:yield re(vector([base[q]for q in (k,)+w]))
        for k in off:
            y=scale(3,vector([hole[k]]+[base[i]for i in w]));add(y,(k,)+w,-4)
            yield re(y)
    # One omitted site. The rank-four erasure complement is a [[4,2,2]] code.
    for i,t in enumerate(labels):
        if t[0]:continue
        w=[sum(bool(units[j][r]) for j in t)for r in I]
        choices=[(1,2,3) if u else (0,) for u in w]
        k=sum(prod(basis(x).get(j,0)for j in t[1:])for x in product(*choices))
        y=[0]*n;y[i]=81;y[0]-=k*(-1)**w.count(4)*3**w.count(0)
        yield y

def elim(rows):
    piv={}
    for rr in rows:
        v=list(map(F,rr))
        for i,p in sorted(piv.items()):
            if v[i]:v=plus(v,scale(-v[i],p))
        i=next((j for j,h in enumerate(v)if h),None)
        if i is None:continue
        v=scale(1/v[i],v)
        for j,p in piv.items():
            if p[i]:piv[j]=plus(p,scale(-p[i],v))
        piv[i]=v
    return piv

def scalar(t,i):
    a,b=t
    return int(a==b and bool(a)==bool(i))
def vec(t,i,w):
    a,b=t
    if i==0:return int(a==w and not b)
    if i==1:return int(b==w and not a)
    return sign((w,a,b)) if len({w,a,b,0})==4 else 0

@cache
def kernel(kind,u,v):
    def value(t):
        if kind==0:return scalar(t[:2],u)*scalar(t[2:],v)
        if kind==1:return sum(vec(t[:2],u,w)*vec(t[2:],v,w)for w in (1,2,3))
        a,b,c,d=t
        if not a*b*c*d:return 0
        return 3*int(a==c and b==d)+3*int(a==d and b==c)-2*int(a==b and c==d)
    return expand(value)
def quadratic(types,rows):
    return re(plus(*(scale(u*v,vector([kernel(j,s,t)for j,s,t in zip(types,a,b)]))
        for u,a in rows for v,b in rows)))

# Explicit invariant tensors on four qubits, represented by real integers.
states=list(product((0,1),repeat=4))
def singlet(i):
    a,b,c,d=L[i]
    return {x:(x[b]-x[a])*(x[d]-x[c])for x in states if x[a]!=x[b] and x[c]!=x[d]}
def spin(i,h):
    # h=0,1,2 lowerings with division by h!.
    return {x:x[i]-x[3] for x in states if sum(x)==h+1 and x[i]!=x[3]}
def elt(t,u,v):
    w=0
    for x,k in v.items():
        y,p=act(t,x)
        w+=k*p*u.get(y,0)
    return w
@cache
def physical(k,i,j):
    if k==0:return expand(lambda t:elt(t,singlet(i),singlet(j)))
    return expand(lambda t:sum(c*elt(t,spin(i,h),spin(j,h))for h,c in enumerate([2,1,2])))
def four_copy():
    rows=list(product([0,1],[0,1],[0,1],[0,1],[0,1,2]))
    terms=[(-1,rows[i])for i in (3,4,8)]+[(1,rows[i])for i in (5,6,7)]
    return re(plus(*(scale(x*y,vector([physical(int(k==4),i,j)for k,(i,j) in enumerate(zip(a,b))]))
        for x,a in terms for y,b in terms)))
def inequalities():
    yield quadratic([0,0,0,0,2],[(1,[1,1,1,1,0])])
    yield quadratic([0,0,1,2,2],[(1,[1,1,0,0,0])])
    for s in (1,-1):
        yield quadratic([0,0,1,1,2],[(1,[0,1,2,2,0]),(s,[1,0,2,2,0])])
    yield quadratic([0,0,1,1,2],[(1,[1,1,2,2,0])])
    yield four_copy()
def primitive(row):
    from math import lcm
    d=lcm(*(x.denominator for x in row))
    t=[int(x*d) for x in row]
    g=reduce(gcd,t)
    return [x//g for x in t] if g else t
def main():
    eq=list(identities())
    piv=elim(eq)
    free=[k for k in range(n) if k not in piv]
    print('variables',n,'equalities',len(eq),'rank',len(piv),'free',free)
    e=[1]+[0]*(n-1)
    pv=elim(eq+[e])
    ff=[i for i in range(n) if i not in pv]
    check(len(ff)==3,'nullity')
    dirs=[]
    for k in ff:
        d=[F(i==k) for i in range(n)]
        for j,a in pv.items():d[j]=-a[k]
        dirs.append(primitive(d))
    ps=list(inequalities())
    normals=[primitive([sum(x*y for x,y in zip(v,w))for w in dirs])for v in ps]
    print('positive forms',normals)
    check(normals==[[0,2,-1],[0,-2,1],[-2,-12,7],[2,12,-7],[0,3,-2],[8,-7,2]],'unexpected normal vectors')
    pv=elim(eq+ps)
    check(len(pv)==n-1,'rigid rank')
    k=next(i for i in range(n) if i not in pv)
    vals=[F(i==k)for i in range(n)]
    for j,a in pv.items():vals[j]=-a[k]
    vals=scale(81/vals[0],vals)
    for row in eq+ps:check(sum(x*y for x,y in zip(row,vals))==0,'inhomogeneous test')
    for t,k in [((1,6,11,12,12),0),((6,11,11,12,12),8),((6,11,12,12,12),0)]:
        i,s=rep[t]
        check(s*vals[i]==k,'contraction')
        print(t,'=',k)
    print('PASS. The six simultaneous inequalities determine all 41 moments.')
    return vals
if __name__=='__main__':main()
