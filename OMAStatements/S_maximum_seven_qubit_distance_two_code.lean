import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from @TheBeems, lefttosolve2/open-math-agents at efd159a31be867ac39d9dc16d1c0c4b326e59832.
-- Only the definitions are retained. The open proposition has been removed.

namespace OMA.S_maximum_seven_qubit_distance_two_code

abbrev Bits := Fin 7 → Fin 2
abbrev QubitOp := Matrix (Fin 2) (Fin 2) ℂ
abbrev CodeOp := Matrix Bits Bits ℂ

noncomputable def pauliX : QubitOp := !![0, 1; 1, 0]
noncomputable def pauliY : QubitOp := !![0, -Complex.I; Complex.I, 0]
noncomputable def pauliZ : QubitOp := !![1, 0; 0, -1]

noncomputable def atSite (j : Fin 7) (A : QubitOp) : CodeOp :=
  Matrix.of fun u v =>
    if ∀ k : Fin 7, k ≠ j → u k = v k then A (u j) (v j) else 0

def detects (P : CodeOp) : Prop :=
  ∀ j : Fin 7, ∀ A : QubitOp, (A = pauliX ∨ A = pauliY ∨ A = pauliZ) →
    ∃ c : ℂ, P * atSite j A * P = c • P

end OMA.S_maximum_seven_qubit_distance_two_code
