"""Optional provenance check against three local Git object databases, even with sparse checkouts."""
from pathlib import Path
from hashlib import sha1
import sys, subprocess
kit = Path(__file__).resolve().parents[1]
if len(sys.argv) != 4:
    raise SystemExit('python3 -B checks/check-revisions.py <openai/math> <formal-conjectures> <open-math-agents>')
def verify(repo, rev, pairs, paths):
    cmd=['git','-C',repo,'ls-tree','-r','-z',rev,'--',*paths]
    tree = subprocess.check_output(cmd)
    entries = {}
    for row in tree.split(b'\0'):
        if not row:continue
        item,key = row.split(b'\t',1)
        mode,kind,oid=item.split()
        if kind==b'blob' and mode in (b'100644',b'100755'):
            entries[key.decode()]=oid.decode()
    for packed, upstream in pairs:
        data = (kit / packed).read_bytes()
        obj = sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        if entries.get(upstream) != obj:
            raise SystemExit('Git file differs: '+upstream)
    print('Matched',len(pairs),'Git blobs at',rev)
a = []
for part in ('OAI','scripts','ComparatorChallenges','docs'):
    for f in sorted((kit/'openai'/part).rglob('*')):
        if f.is_file():
            a.append((f.relative_to(kit).as_posix(),'lean/'+f.relative_to(kit/'openai').as_posix()))
a.extend([('openai/LICENSE','LICENSE'), ('openai/lean-toolchain','lean/lean-toolchain'),
          ('changes/openai-lakefile.lean.original','lean/lakefile.lean'),
          ('changes/openai-lake-manifest.json.original','lean/lake-manifest.json')])
verify(sys.argv[1],'a2bbc6fd79ca59f967fa6599169d1e688ca75185',a,
       ['lean/OAI','lean/scripts/plane-coloring','lean/ComparatorChallenges','lean/docs/158.md',
        'LICENSE','lean/lean-toolchain','lean/lakefile.lean','lean/lake-manifest.json'])
b = []
for f in sorted((kit/'formal').rglob('*')):
    if not f.is_file() or f.name=='fc-options.txt': continue
    k=f.relative_to(kit/'formal').as_posix()
    b.append((f.relative_to(kit).as_posix(),'LICENSE' if k=='LICENSE-FC' else k))
verify(sys.argv[2],'9097e2f90e66d2f6244209cb1c07f7120d17ec53',b,
       ['FormalConjecturesForMathlib','FormalConjecturesForMathlib.lean','FormalConjecturesUtil',
        'FormalConjecturesUtil.lean','FormalConjectures/ErdosProblems/508.lean','lean-toolchain',
        'lake-manifest.json','LICENSE'])
c = [('checks/'+x,'tools/'+x if x.endswith('.lean') else x)
     for x in ('oma_audit.lean','oma_guard.lean','LICENSE','NOTICE')]
verify(sys.argv[3],'4f0738a66170f2fcc204437196f1bbfc1483f938',c,[y for x,y in c])

