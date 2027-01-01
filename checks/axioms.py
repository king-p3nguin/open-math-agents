"""Check the exact set of Lean audit reports expected in an isolated run."""
import re, sys
from pathlib import Path
name, log = sys.argv[1:]
text = Path(log).read_text()
if name not in ('published','pinned'):
    sys.exit('Unknown edition')
expected = ['OAI.Geometry.PlaneColoring.not_properColoring_six',
            'OAI.Geometry.PlaneColoring.chromaticNumber_unitDistanceGraph']
expected += (['Erdos508.HadwigerNelsonProblem.answer', 'Erdos508.HadwigerNelsonProblem']
             if name == 'published' else ['samePlane508','plane_seven_508','OMA.answer','OMA.solution'])
permitted = {'propext', 'Classical.choice', 'Quot.sound'}
if re.search(r'(^|\s)(?:error(?:\([^)]+\))?:|sorryAx\b|Lean\.ofReduceBool\b)',text):
    sys.exit('Unacceptable diagnostic or axiom')
seen = set()
for theorem, names in re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",text,flags=re.M):
    if theorem not in expected or theorem in seen:
        sys.exit('Unexpected or repeated report: '+theorem)
    extra = {n.strip() for n in names.split(',') if n.strip()} - permitted
    if extra:
        sys.exit('Extra axioms for '+theorem+': '+repr(extra))
    seen.add(theorem)
if set(expected) != seen:
    sys.exit('Missing axiom reports: '+repr(set(expected)-seen))
print('Accepted all',len(seen),'axiom reports')

