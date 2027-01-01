"""Integer verification of the orthogonal pair inequality. See proof.md.
Python 3.10 or later, no external modules or floating point arithmetic.
"""
from collections import defaultdict
from itertools import product,permutations,combinations_with_replacement as cwr
from math import prod
from pathlib import Path
import json,sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from combinatorics import R,check,wt,parity,plus,mul
Z=(0,)*5
letters=range(4)
words=list(product(letters,repeat=5))
B=[None]+[list(cwr(letters,k)) for k in (1,2,3,4)]
gens=[(0,3,2,2,3),(2,2,3,0,3),(2,3,0,3,2),(3,0,3,2,2),(1,2,2,1,3)]
group=[Z]
for q in gens:
    check(all(not parity(q,x)for x in R),'Pauli does not preserve Q')
    group+=[plus(u,q)for u in group]
check(len(set(group))==32,'Pauli group size')

def times(i,j):
    a=[[B[i+j].index(tuple(sorted(u+v))) for v in B[j]]for u in B[i]]
    def mult(x,y):
        return (a[x[0]][y[0]],a[x[1]][y[1]],a[x[2]][y[2]],a[x[3]][y[3]],a[x[4]][y[4]])
    return mult
square=times(1,1)
quartic=times(2,2)
cubtimes=times(3,1)

def trace_products():
    # W[v,u] is 8 Re Tr(Q e_u Q e_v*). The second output is 8 Tr(Q U spin(Q) U*).
    W=defaultdict(lambda:defaultdict(int));C=defaultdict(int)
    for u in words:
        r=wt(u)
        for a,x in R.items():
            b,i=mul(a,u)
            for c,y in R.items():
                v,j=mul(b,c)
                k=(i+j+wt(v)-r)%4
                if k%2:continue
                f=x*y*(-1 if k==2 else 1)
                W[v][u]+=f
                C[square(u,v)]+=f*(-1)**wt(c)
    check(all(W[u][v]==f for u in W for v,f in W[u].items()),'symmetry of the real Gram matrix')
    return W,C
def left(a,b):
    # e_a e_b = sign e_(a xor b), with e_j=-i sigma_j for an active letter.
    return -1 if a and b and (b-a)%3!=1 else 1
def lifting(p):
    F=defaultdict(int)
    for t,x in p.items():
        for g in group:
            sign=(-1)**parity((0,0,0,0,1),g)
            loc=[]
            for j,a in enumerate(t):
                pair=B[2][a]
                sign*=prod(left(g[j],b) for b in pair)
                loc.append(B[2].index(tuple(sorted(b^g[j]for b in pair))))
            F[tuple(loc)]+=x*sign
    return F
def add_product(Q,k,A,B):
    aa=[(x,a)for x,a in A.items()if a]
    bb=[(y,k*b)for y,b in B.items()if b]
    for x,a in aa:
        for y,b in bb:Q[quartic(x,y)]+=a*b
def polynomial():
    W,C=trace_products()
    N={square(w,w):1 for w in words}
    D=C.copy();E=C.copy()
    for m in N:
        D[m]-=16
        E[m]-=24
    F=lifting({(0,0,0,7,7):1,(0,0,0,9,9):1,(0,0,4,7,4):1,(0,0,4,9,0):-1,(2,0,2,1,1):2})
    G=lifting({(2,1,1,6,0):1})
    den,*terms=json.loads(Path(__file__).with_name('identity.json').read_text())
    check(type(den)==int and den>0,'denominator')
    A=defaultdict(int)
    add_product(A,den,D,E)
    add_product(A,-768*den,F,F)
    add_product(A,-768*112*den,G,G)
    for n,t,v in terms:
        check(type(n)==int and len(t)==5 and all(type(i)==int and 0<=i<20 for i in t)
              and tuple(v) in W,'KL witness term')
        for u,b in W[tuple(v)].items():A[cubtimes(t,u)]-=n*b
    print('Linear equations with cubic multipliers:',len(terms),flush=True)
    return {k:v for k,v in A.items() if v}

# A signed local Clifford followed by a site permutation. The output site j
# takes the input at site pi[j] and uses the signed axis map at site j.
swap=(1,0,2,3,4)
axes=((0,-1,-3,-2),(0,-1,-3,-2),(0,-3,-2,-1),(0,2,1,-3),(0,-3,-2,-1))
cyc=(1,2,3,4,0)
def validate(pi,A):
    for f in A:
        check(sorted(map(abs,f))==list(letters) and not f[0],'axis permutation')
        check(mul((abs(f[1]),),(abs(f[2]),))==((abs(f[3]),),1 if prod(f[1:])>0 else 3),
              'improper rotation')
    for x,a in R.items():
        v=[f[x[i]] for f,i in zip(A,pi)]
        check(R.get(tuple(map(abs,v)))==a*(-1)**sum(i<0 for i in v),'Clifford does not preserve Q')
def rules():
    validate(cyc,[tuple(letters)]*5);validate(swap,axes)
    # Each rule is a list of local monomial substitutions with signs, and a site order.
    for g in gens:
        yield [table([(b^h,left(h,b))for b in letters]) for h in g],tuple(range(5))
    yield [table([(x,1)for x in letters])]*5,cyc
    yield [table([(abs(x),-1 if x<0 else 1) for x in f])for f in axes],swap
    yield [table([(x,-1 if x else 1)for x in letters])]*5,tuple(range(5))
def table(local):
    def entry(t):
        w,z=zip(*(local[b]for b in t))
        return B[4].index(tuple(sorted(w))),prod(z)
    return list(map(entry,B[4]))
def quotient(A):
    # A sign-reversing loop kills an entire orbit. Otherwise the signed sum
    # of coefficients must vanish. The full group is finite.
    moves=list(rules());num=neg=total=0
    while A:
        t=next(iter(A));todo=[t];phase={t:1};conflict=False
        s=0
        for x in todo:
            c=phase[x];s+=c*A.pop(x,0)
            for T,p in moves:
                a,i=T[0][x[p[0]]];b,j=T[1][x[p[1]]];d,k=T[2][x[p[2]]]
                e,l=T[3][x[p[3]]];f,m=T[4][x[p[4]]]
                u=(a,b,d,e,f);sign=c*i*j*k*l*m
                if u not in phase:
                    phase[u]=sign;todo.append(u)
                elif phase[u]!=sign:conflict=True
        check(conflict or not s,('uncancelled orbit',t,s))
        total+=len(todo);neg+=int(conflict);num+=1
    print('Signed orbits tested:',num,'of which sign-reversing:',neg,'monomials visited:',total)
if __name__=='__main__':
    quotient(polynomial())
    print('PASS. For orthogonal rank-six codes (s-2)(s-3) is nonnegative.')
