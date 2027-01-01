"""Independent replay of H1. Reconstruct levels as sets using Python big integers.
Compare both labeled edges and widths with the GMP implementation. Run from this folder.
"""
from time import monotonic
start=monotonic()
dsbytes=bytes((j//16 + j%16) for j in range(256))
def digitsum(n):
    return sum(n.to_bytes((n.bit_length()+7)//8, 'little').translate(dsbytes))
def strip(y):
    e=0
    while y%16==0:
        e+=1
        y//=16
    return y,e
def levels():
    with open('edges.tsv') as f:
        prev=1
        s=set()
        for line in f:
            i,j,k,e=map(int,line.split())
            if i!=prev:
                assert i==prev+1
                yield s
                s=set()
                prev=i
            assert (j,k,e) not in s
            s.add((j,k,e))
        yield s
        assert prev==926
        yield set()
current={1}
count=0
tests=0
for i,expected in enumerate(levels(),1):
    nxt=set()
    edges=set()
    count+=len(current)
    for j,x in enumerate(sorted(current)):
        assert x%16!=0
        L=len(format(x,'x'))
        U=L+len(format(L,'x'))+2
        # Check the full residue filter before any digit test.
        for k in range(6,15*U+1,5):
            if ((x%15)*k-k)%15:continue
            tests+=1
            y=x*k
            if digitsum(y)!=k:continue
            t,e=strip(y)
            edges.add((j,k,e))
            nxt.add(t)
    assert edges==expected, (i,edges^expected)
    a,b,c,_,tot,num,_=map(int,open('width.tsv').readlines()[i-1].split())
    assert (i,len(current),len(nxt),count,tests)==(a,b,c,tot,num)
    if i==926:
        assert len(nxt)==1
        y=next(iter(nxt))
        assert y==int(open('endpoints.txt').read(),16)
        assert digitsum(19989*y)==19989
    current=nxt
    if i%50==0 or i>923:
        print('depth',i,'states',count,'tests',tests,'endpoints',len(current),'time',round(monotonic()-start,3),flush=True)
assert i==927 and not current
print("All labeled edges and both final levels match.")

