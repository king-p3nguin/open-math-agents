from pathlib import Path
import sys
def make_guard(root,tools):
 s=(root/'Adapt508.lean').read_text()
 head,body=s.split('\n\n',1)
 assert head=='import FormalConjectures.ErdosProblems.«508»\nimport OAI.Geometry.PlaneColoring.Main'
 checks="""
#oma_guard value OMA.solution @Erdos508.HadwigerNelsonProblem Erdos508.HadwigerNelsonProblem.answer
#print axioms OAI.Geometry.PlaneColoring.not_properColoring_six
#print axioms OAI.Geometry.PlaneColoring.chromaticNumber_unitDistanceGraph
#print axioms samePlane508
#print axioms plane_seven_508
#print axioms OMA.answer
#oma_axioms _root_.OMA.solution skipping _root_.Erdos508.HadwigerNelsonProblem.answer
"""
 insert='\n'.join((tools/f'oma_{n}.lean').read_text() for n in ['guard','audit'])
 (root/'Guard508.lean').write_text(head+'\n'+insert+'\n\n'+body+checks)
if __name__=='__main__':make_guard(Path(sys.argv[1]),Path(sys.argv[2]))

