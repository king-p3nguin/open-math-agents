"""Check the Lean report for the exported statements. The Lean run must succeed first."""
from pathlib import Path
import re, sys
output=Path(sys.argv[1]).read_text()
for name in ['H16Data.complete', 'H16Data.lastRow','OMA.solution',
             'HarshadSweep.frontier_exact','HarshadSweep.frontier_value',
             'HarshadSweep.path_unique','HarshadSweep.sharp']:
    p = re.escape("'"+name+"'")
    if re.search(p+r' does not depend on any axioms',output):
        continue
    matched=re.search(p+r' depends on axioms:\s*\[([^\]]*)\]',output)
    if not matched:
        raise ValueError('Missing axiom report for '+name)
    extra = {z.strip() for z in matched[1].split(',')} - {'propext','Classical.choice','Quot.sound'}
    if extra:
        raise ValueError((name,extra))
print('All seven statements passed the dependency audit.')
