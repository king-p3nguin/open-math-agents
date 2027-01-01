import OqpA49
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases

/-!
# Bounds in the seven-qubit statement's coordinates

The definitions from the Left to Solve statement are reproduced below by
permission of its Apache-2.0 license (original credit @TheBeems).
Upstream commit efd159a31be867ac39d9dc16d1c0c4b326e59832.
The statement's unproved proposition is not imported or assumed.
The bounds come from Chucheng Xiang's Lean proof, commit
b528adabba2594c9f02fec7039d7a74830c117f2. The trace calculation follows
the argument of @huurou in the project's H3 proof.
-/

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

open Matrix OqpA49 OMA.S_maximum_seven_qubit_distance_two_code
open scoped Matrix

namespace SevenBounds

def enc : Bits ≃ QubitIdx 7 where
  toFun x i := finTwoEquiv (x i)
  invFun x i := finTwoEquiv.symm (x i)
  left_inv x := by funext i; exact finTwoEquiv.left_inv _
  right_inv x := by funext i; exact finTwoEquiv.right_inv _

abbrev Old := Matrix (QubitIdx 7) (QubitIdx 7) ℂ

def move (A : Old) : CodeOp := A.submatrix enc enc

theorem move_inj : Function.Injective move := by
  intro A B h
  apply Matrix.ext
  intro i j
  have t := congrArg (fun M : CodeOp => M (enc.symm i) (enc.symm j)) h
  simpa only [move, submatrix_apply, Equiv.apply_symm_apply] using t

theorem move_onto : Function.Surjective move := by
  intro A
  refine ⟨A.submatrix enc.symm enc.symm, ?_⟩
  apply Matrix.ext
  intro i j
  simp only [move, submatrix_apply, Equiv.symm_apply_apply]

theorem move_mul (A B : Old) : move (A * B) = move A * move B :=
  (Matrix.submatrix_mul_equiv A B enc enc enc).symm

theorem move_star (A : Old) : move Aᴴ = (move A)ᴴ :=
  (Matrix.conjTranspose_submatrix A enc enc).symm

theorem move_smul (c : ℂ) (A : Old) : move (c • A) = c • move A := rfl

theorem move_rank (A : Old) : (move A).rank = A.rank := Matrix.rank_submatrix A enc enc

noncomputable def sigma : Fin 3 → QubitOp := ![pauliX, pauliY, pauliZ]

theorem sigma_eq (p : Fin 3) (a b : Fin 2) :
    pauli1 p.succ (finTwoEquiv a) (finTwoEquiv b) = sigma p a b := by
  fin_cases p <;> fin_cases a <;> fin_cases b <;> rfl

theorem move_pauli (j : Fin 7) (p : Fin 3) :
    move (pauliMat (weight1Pauli j p)) = atSite j (sigma p) := by
  apply Matrix.ext
  intro x y
  simp only [move, Matrix.submatrix_apply, pauliMat, Matrix.of_apply, weight1Pauli,
    singleAt, atSite]
  by_cases h : ∀ k : Fin 7, k ≠ j → x k = y k
  · rw [ite_eq_left h, Finset.prod_eq_single j]
    · rw [Function.update_self]
      exact sigma_eq p _ _
    · intro k _ hk
      rw [Function.update_of_ne hk]
      change (if finTwoEquiv (x k) = finTwoEquiv (y k) then (1 : ℂ) else 0) = 1
      rw [h k hk, ite_eq_left rfl]
    · simp
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨k, hkj, hxy⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    rw [Function.update_of_ne hkj]
    change (if finTwoEquiv (x k) = finTwoEquiv (y k) then (1 : ℂ) else 0) = 0
    exact ite_eq_right (fun e => hxy (finTwoEquiv.injective e))

theorem detects_iff (P : Old) : detects (move P) ↔
    ∀ s : PauliStr 7, pauliWeight s = 1 → ∃ c : ℂ,
      P * pauliMat s * P = c • P := by
  constructor
  · intro h s hs
    obtain ⟨j, p, rfl⟩ := exists_weight1Pauli_of_weight_one hs
    have hp : sigma p = pauliX ∨ sigma p = pauliY ∨ sigma p = pauliZ := by
      fin_cases p
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    obtain ⟨c, hc⟩ := h j _ hp
    refine ⟨c, move_inj ?_⟩
    rw [move_mul, move_mul, move_pauli, move_smul]
    exact hc
  · intro h j A hA
    have hu : ∃ p : Fin 3, A = sigma p := by
      rcases hA with hA | hA | hA
      · exact ⟨0, hA⟩
      · exact ⟨1, hA⟩
      · exact ⟨2, hA⟩
    obtain ⟨p, rfl⟩ := hu
    obtain ⟨c, hc⟩ := h _ (pauliWeight_weight1Pauli j p)
    refine ⟨c, ?_⟩
    rw [← move_pauli, ← move_mul, ← move_mul, hc, move_smul]

theorem trace_rank (P : Old) (hi : P * P = P) : P.trace = (P.rank : ℂ) := by
  have hp : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin :=
    (LinearMap.isProj_range_iff_isIdempotentElem P.mulVecLin).mpr <| by
      change P.mulVecLin.comp P.mulVecLin = P.mulVecLin
      rw [← Matrix.mulVecLin_mul, hi]
  rw [Matrix.rank]
  exact (Matrix.trace_toLin'_eq P).symm.trans hp.trace

def Has (k : ℕ) : Prop := ∃ P : CodeOp, Pᴴ = P ∧ P * P = P ∧ P.rank = k ∧ detects P

theorem equiv (k : ℕ) : Has k ↔ ExistsQuantumCode 7 k := by
  constructor
  · rintro ⟨A, ha, hi, hr, hd⟩
    obtain ⟨P, rfl⟩ := move_onto A
    have hp : P * P = P := move_inj ((move_mul _ _).trans hi)
    refine ⟨P, move_inj ((move_star _).trans ha), hp, ?_, (detects_iff P).mp hd⟩
    rw [trace_rank P hp, ← move_rank, hr]
  · rintro ⟨P, h⟩
    refine ⟨move P, ?_, ?_, ?_, (detects_iff P).mpr h.kl⟩
    · rw [← move_star, h.hermitian.eq]
    · rw [← move_mul, h.idempotent]
    · rw [move_rank]
      exact_mod_cast (trace_rank P h.idempotent).symm.trans h.trace_eq

theorem bounds : Has 24 ∧ ∀ k, Has k → k ≤ 25 :=
  ⟨(equiv 24).mpr general_code_bounds.1, fun k h => general_upper_bound k ((equiv k).mp h)⟩

theorem dichotomy :
    (Has 25 ∧ ∀ k, Has k → k ≤ 25) ∨
    (Has 24 ∧ ∀ k, Has k → k ≤ 24) := by
  by_cases h : Has 25
  · exact .inl ⟨h, bounds.2⟩
  refine .inr ⟨bounds.1, fun k hk => ?_⟩
  have := bounds.2 k hk
  have hne : k ≠ 25 := fun e => h (e ▸ hk)
  omega

#print axioms equiv
#print axioms bounds
#print axioms dichotomy
end SevenBounds
