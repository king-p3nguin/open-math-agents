import FormalConjectures.ErdosProblems.«508»

/-!
# Erdős 508 — compatibility with the 31 December 2026 proof

Copyright 2025 The Formal Conjectures Authors.
The graph transport below is adapted from OpenAI, Apache License 2.0.
Source: https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Geometry/PlaneColoring/Erdos508.lean
Credit: OpenAI for the proof of seven, including the proof against arbitrary six-colorings.
Credit: @king-p3nguin for adapting the transport to Left to Solve with Codex.
Changes: use the pinned subtype graph, factor out the equivalence for all colors,
and make the new graph result an explicit premise in this compatibility check.
-/

open SimpleGraph

theorem samePlane508 :
    (UnitDistancePlaneGraph Set.univ).chromaticNumber =
    (SimpleGraph.fromRel (fun x y : EuclideanSpace ℝ (Fin 2) => dist x y = 1)).chromaticNumber := by
  let e : UnitDistancePlaneGraph Set.univ ≃g
      SimpleGraph.fromRel (fun x y : EuclideanSpace ℝ (Fin 2) => dist x y = 1) :=
    { toEquiv := Equiv.Set.univ _
      map_rel_iff' := by
        intro x y
        simp only [SimpleGraph.fromRel_adj, Equiv.Set.univ_apply, UnitDistancePlaneGraph,
          Subtype.dist_eq, dist_comm y.val x.val, or_self]
        exact and_iff_right_of_imp fun h => dist_ne_zero.mp (by rw [h]; exact one_ne_zero) }
  exact SimpleGraph.chromaticNumber_congr e

theorem transfer508
    (h : (SimpleGraph.fromRel (fun x y : EuclideanSpace ℝ (Fin 2) => dist x y = 1)).chromaticNumber = 7) :
    (UnitDistancePlaneGraph Set.univ).chromaticNumber = 7 :=
  samePlane508.trans h

theorem transfer508_iff :
    (UnitDistancePlaneGraph Set.univ).chromaticNumber = 7 ↔
    (SimpleGraph.fromRel (fun x y : EuclideanSpace ℝ (Fin 2) => dist x y = 1)).chromaticNumber = 7 := by
  rw [samePlane508]

noncomputable def OMA.answer : ℕ∞ := 7

/-- This test has an explicit extra hypothesis for the external result. -/
theorem answerForm508
    (hOpenAI : (SimpleGraph.fromRel (fun x y : EuclideanSpace ℝ (Fin 2) => dist x y = 1)).chromaticNumber = 7) :
    Erdos508.HadwigerNelsonProblem.answer = OMA.answer → type_of% @Erdos508.HadwigerNelsonProblem := by
  intro h
  rw [h]
  exact transfer508 hOpenAI

#print axioms samePlane508
#print axioms transfer508_iff
#print axioms OMA.answer
