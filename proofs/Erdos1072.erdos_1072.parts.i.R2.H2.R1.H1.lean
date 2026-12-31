import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R2_H2_R1

-- Credit: @king-p3nguin
-- The empty branch of @thread3d's split imposes contradictory premises.
-- The unboundedness assertion in the nonempty branch is separate.

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R2_H2_R1.H1 := by
  intro hempty p hp
  rw [hempty] at hp
  exact (Set.notMem_empty p hp).elim
