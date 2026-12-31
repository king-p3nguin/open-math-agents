import OMAReductions.R_oeis_a083439_R2

-- Credit: @king-p3nguin
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fcb709a626dffc05917c79e36a079e550348f15c/reductions/oeis-a083439.R2.lean#L49 (via LTS Wiki)
-- Robert Israel's observation in A083439. The shift excludes the initial 3.
-- The reduction proves the congruence by induction starting at 7.

theorem OMA.solution : OMA.R_oeis_a083439_R2.H1 := by
  exact OMA.R_oeis_a083439_R2.israel
