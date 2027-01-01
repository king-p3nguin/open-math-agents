"""Recover the surviving path and compare with the original raw witness from the parent.
Pass the path to the pinned R1.H3.R1.H1.R2.lean file. No network access needed.
"""
from itertools import groupby
from pathlib import Path
import re,sys

root = Path(__file__).resolve().parent
src = Path(sys.argv[1]).read_text()
chunk = src.split('theorem last_branch16 :',1)[1].split('lemma norm_step',1)[0]
x, packed = [int(w,16) for w in re.findall(r'0x[0-9a-fA-F]+',chunk)]
assert not packed >> (20*926)
states = {1}
history = []
with (root/'edges.tsv').open() as f:
    edges = (tuple(map(int,t.split())) for t in f)
    for d, group in groupby(edges, key=lambda e:e[0]):
        assert d == len(history)+1
        parents = sorted(states)
        nxt = {}
        for _,j,k,e in group:
            u = parents[j]
            v = u*k >> (4*e)
            assert v << (4*e) == u*k and v % 16 and v not in nxt
            nxt[v] = (u,k,e)
        history.append(nxt)
        states = nxt.keys()
assert len(history) == 926
end, = states
assert end == int((root/'endpoints.txt').read_text(),16)
a = end
steps = []
for d in range(926,0,-1):
    a,k,e = history[d-1][a]
    steps.append((d,k,e))
assert a == 1
steps.reverse()
path = ''.join(f'{d}\t{k}\t{e}\n' for d,k,e in steps)
p = root/'path.tsv'
if p.exists():
    assert path == p.read_text()
else:
    p.write_text(path)
def digitsum(n):
    return sum(int(c,16) for c in format(n,'x'))
z = 0
for d,k,e in steps:
    assert k == (packed >> (20*(d-1))) % (1<<20)
    v = a*k
    assert k >= 2 and k % 5 == 1 and digitsum(v) == k
    assert (v & -v).bit_length()-1 in range(4*e,4*e+4)
    a = v >> (4*e)
    z += e
assert a == end and x == (a << (4*z)) and z == 230
assert 19989 % 15 and 19989 % 5 != 1 and digitsum(19989*x) == 19989
print(f'All {len(steps)} multipliers match. {z} trailing zeros removed. Endpoint has {len(format(end,"x"))} hexadecimal digits.')
print('The unrestricted 927th step with multiplier 19989 also checks.')
