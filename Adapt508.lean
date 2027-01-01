import FormalConjectures.ErdosProblems.«508»
import OAI.Geometry.PlaneColoring.Main

-- Problem: Erdős Problem 508 — HadwigerNelsonProblem
-- Upstream: FormalConjectures/ErdosProblems/508.lean, revision 9097e2f90e66d2f6244209cb1c07f7120d17ec53
-- Source: https://www.erdosproblems.com/508
-- Source: https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Geometry/PlaneColoring/Main.lean#L40
-- Source: https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Geometry/PlaneColoring/Erdos508.lean
-- Credit: OpenAI for the mathematical proof and Lean formalization of seven.
-- Credit: @king-p3nguin for the Left to Solve adaptation with Codex assistance.
-- Copyright 2025 The Formal Conjectures Authors. Apache License 2.0.
-- Uses the pinned graph and answer convention. The source transport below has
-- been factored into an equality of chromatic numbers for both graph models.

open SimpleGraph

noncomputable def OMA.answer : ℕ∞ := 7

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

theorem plane_seven_508 : (UnitDistancePlaneGraph Set.univ).chromaticNumber = 7 :=
  samePlane508.trans OAI.Geometry.PlaneColoring.chromaticNumber_unitDistanceGraph

theorem OMA.solution : Erdos508.HadwigerNelsonProblem.answer = OMA.answer →
    type_of% @Erdos508.HadwigerNelsonProblem := by
  intro h
  rw [h]
  exact plane_seven_508
