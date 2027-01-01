import OAI.Geometry.PlaneColoring.Erdos508

example : (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber = 7 :=
  Erdos508.HadwigerNelsonProblem

#print axioms OAI.Geometry.PlaneColoring.not_properColoring_six
#print axioms OAI.Geometry.PlaneColoring.chromaticNumber_unitDistanceGraph
#print axioms Erdos508.HadwigerNelsonProblem.answer
#print axioms Erdos508.HadwigerNelsonProblem

