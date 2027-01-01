import HarshadTerminal
import HarshadEndpoint

-- Credit: @king-p3nguin
-- Credit: @Cube-Oakley for the parent reduction and last_exception_16.
-- Credit: @PythonProgrammer77 for the 926-step witness used by last_branch16.
-- https://github.com/PythonProgrammer77/open-math-agents/blob/23756ba05bdfe5136a9f99e26f123fefb549c955/supplements/2026-12-28/harshad/p16.path

open OMA.S_harshad_quotient_sequences_from_one_terminate

/-- The normalized restricted frontier at depth 926 has at most one element. -/
theorem OMA.solution : OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H1_R2.H1 :=
  HarshadSweep.certified_H1 H16Data.complete

/-- Sharpness for the last possible nonmultiple of 15 on a base-16 path. -/
theorem HarshadSweep.sharp :
    IsGreatest {n : ℕ | 0 < n ∧ ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ i < n, 2 ≤ digitSum 16 (a (i + 1)) ∧
        a (i + 1) = a i * digitSum 16 (a (i + 1))) ∧ ¬ 15 ∣ digitSum 16 (a n)} 927 :=
  OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H1_R2.last_exception_16 OMA.solution

namespace HarshadSweep

theorem frontier_exact : (next16^[926] {1}).card = 1 ∧ next16^[927] {1} = ∅ :=
  terminal_profile OMA.solution

theorem frontier_value : next16^[926] {1} = {H16Data.fixedEnd} :=
  singletonOfRoute H16Data.lastRow frontier_exact.1

theorem path_unique :
    ∃ a : ℕ → ℕ, branch 926 a ∧ ∀ c, branch 926 c → ∀ i ≤ 926, c i = a i :=
  forced_prefix OMA.solution

end HarshadSweep
