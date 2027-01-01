"""Exact row reduction for the spin-pair inequality. Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import factorial, prod

def unit(j):
    return tuple(int(i == j) for i in range(5))

empty = (0,)*5
def add(x, y):
    return tuple(i+j for i, j in zip(x, y))

def powers(factors):
    out = {empty: 1}
    for f in factors:
        u = {}
        for mon, v in out.items():
            for k, s in f.items():
                y = add(mon, k)
                u[y] = u.get(y, 0) + v*s
        out = {k: v for k, v in u.items() if v}
    return out

def profile(p):
    e, a, b, c, h = p
    return a+b+h, a+c+h, b+c+h

def key(p):
    x, y, z = sorted(profile(p))
    return None if p[4] % 2 or 1 in (x, y, z) else (x, y, z, p[4])

def count(p):
    e, a, b, c, h = p
    return factorial(7) // prod(factorial(i) for i in p) * 3**(a+b+c) * 6**h

terms = list(combinations_with_replacement(range(5), 7))
patterns = [tuple(m.count(i) for i in range(5)) for m in terms]
keys = sorted(set(key(p) for p in patterns if key(p) is not None))
index = {k:i for i,k in enumerate(keys)}
def vec():
    return [F(0)]*len(keys)
def put(g,p,x):
    k=key(p)
    if k is not None:
        g[index[k]] += x
def moment(i):
    g=vec()
    p=(7-i, i, 0, 0, 0)
    put(g,p,count(p))
    return g
def plus(g,h,scale=1):
    return [s+scale*t for s,t in zip(g,h)]
basis = {}
def reduce_row(g):
    for i,h in sorted(basis.items()):
        if g[i]:
            g=plus(g,h,-g[i])
    return g
def impose(g):
    g=reduce_row(g)
    for i,s in enumerate(g):
        if s:
            basis[i]=[x/s for x in g]
            return

# First two replicas of a pure state are invariant under a right swap.
cross=[[1,3,0,0,0], [1,-1,0,0,0], [0,0,1,1,2],
       [0,0,1,1,-2], [0,0,1,-1,0]]
polys=[{unit(i):x for i,x in enumerate(row) if x} for row in cross]
for m,p in zip(terms,patterns):
    g=vec()
    put(g,p,128)
    for z,w in powers(polys[i] for i in m).items():
        put(g,z,-w)
    impose(g)

# Test AB=A or AB=0 and A E B=0 against one additional shell of A.
for spin in range(2):
    for k in range(8):
        h=[vec() for _ in range(4)]
        for p in patterns:
            x,y,z=profile(p)
            if z!=k:
                continue
            e,a,b,c,d=p
            for g,u in zip(h,[1,3*e-a,b+c-d,c-b]):
                put(g,p,u*count(p)*(-1)**(spin*y))
        if not spin:
            h[0]=plus(h[0],moment(k),-128)
        for g in h:
            impose(g)

print('variables',len(keys),'rank',len(basis),'free',len(keys)-len(basis))
m=moment(0)
if not any(reduce_row(m)):
    raise ArithmeticError('inconsistent normalization')
t=moment(2)
for i,(a,b) in enumerate([(1,0),(0,0),(0,1),(7,1),(21,-2),(42,-2),(42,1),(15,1)]):
    if any(reduce_row(plus(plus(moment(i),m,-a),t,-b))):
        raise ArithmeticError('shell',i)
print('shell identities OK')

E,A,B,C,H=map(unit,range(5))
all_letters={E:1,A:3,B:3,C:3,H:6}
contrast={B:1,H:-1}
pair={add(E,B):3,add(E,H):6,add(A,C):-9}
def square(l,j,shell):
    poly=powers([contrast]*l + [pair]*j + [all_letters]*(7-l-2*j))
    g=vec()
    for p,q in poly.items():
        a,_,c=profile(p)
        put(g,p,shell.get(a,0)*shell.get(c,0)*q)
    return g

rows=[
 (0,0,{2:2,3:-1},F(43,462)),
 (0,1,{3:5,6:3},F(116,99)),
 (1,1,{2:6,4:-5},F(35,2376)),
 (1,2,{3:3,5:-1},F(105,44)),
 (0,3,{3:5,4:2},F(805,132))
]
g=plus(t,m,-7)
for l,j,w,a in rows:
    if a<=0:
        raise ArithmeticError('sign')
    g=plus(g,square(l,j,w),a)
r=reduce_row(g)
if any(r):
    raise ArithmeticError([(keys[i],s) for i,s in enumerate(r) if s])
print('7 - t = five positive multiples of squares, exact residual zero')
