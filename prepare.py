"""Materialize one of two isolated Erdős 508 source trees. No download in this step."""
import hashlib, json, shutil, subprocess as sp, sys
from pathlib import Path

base = Path(__file__).resolve().parent
if len(sys.argv) != 2 or sys.argv[1] not in ['published', 'pinned']:
    sys.exit('usage: python3 -B prepare.py published|pinned')
edition = sys.argv[1]
dst = base / 'work' / edition
src = base / 'openai'
fc = base / 'formal'
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def verify(root, file):
    count = 0
    for line in file.read_text().splitlines():
        expected, rel = line.split('  ', 1)
        if digest(root / rel) != expected:
            sys.exit(f'Mismatch in {rel}')
        count += 1
    print('Verified',count,'source files for',edition)
verify(base, base / 'SHA256SUMS')
if dst.exists():
    verify(dst, base / 'checks' / (edition + '.sha256'))
    sys.exit()
dst.mkdir(parents=True, exist_ok=False)
for x in ['OAI', 'scripts', 'ComparatorChallenges', 'docs']:
    shutil.copytree(src / x, dst / x)
for x in ['LICENSE','lean-toolchain','lake-manifest.json','lakefile.lean','pinned.tsv']:
    shutil.copy2(src / x, dst / x)
shutil.copy2(base / 'compare.sh', dst / 'compare.sh')
if edition == 'published':
    shutil.copy2(base / 'checks' / 'AuditOpenAI.lean',dst / 'AuditOpenAI.lean')
else:
    from migrate import transform
    count = 0
    for f in sorted((src / 'OAI').rglob('*.lean')):
        p = f.relative_to(src)
        old = f.read_text()
        new = transform(p.as_posix(), old)
        if new != old:
            (dst / p).write_text(new)
            count += 1
    print('Ported',count,'OpenAI files to the pinned Mathlib API')
    for x in ['FormalConjecturesForMathlib','FormalConjecturesUtil','FormalConjectures']:
        shutil.copytree(fc / x, dst / x)
    for x in ['FormalConjecturesForMathlib.lean','FormalConjecturesUtil.lean','LICENSE-FC','lean-toolchain']:
        shutil.copy2(fc / x, dst / x)
    original = json.loads((src / 'lake-manifest.json').read_text())
    pinned = json.loads((fc / 'lake-manifest.json').read_text())
    original['packages'] = pinned['packages']
    m = next(x for x in original['packages'] if x['name']=='mathlib')
    assert m['rev'] == '0df444a360eaa60ab8c11dca51a86af692955474'
    m['scope'] = ''
    m['inputRev'] = m['rev']
    (dst / 'lake-manifest.json').write_text(json.dumps(original,ensure_ascii=False,indent=1)+'\n')
    (dst / 'pinned.tsv').write_text(''.join(f"{x['name']}\t{x['url']}\t{x['rev']}\n"for x in original['packages']))
    cfg = (src / 'lakefile.lean').read_text()
    cfg = cfg.replace('https://github.com/leanprover-community/mathlib4.git', m['url'])
    cfg = cfg.replace('d13f23b723b8a846827a245b89c10fc7d3f11612', m['rev'])
    (dst / 'lakefile.lean').write_text(cfg+(fc / 'fc-options.txt').read_text())
    for x in ['Adapt508.lean','Audit508.lean']:
        shutil.copy2(base / x, dst / x)
    sp.run([sys.executable,'-B',str(base/'checks'/'guard.py'),str(dst),str(base/'checks')],check=True)
verify(dst,base / 'checks' / (edition + '.sha256'))

