import OMAReductions.R_oeis_a131614_R1_H1_R1
import Mathlib
/-! `3^100 ≡ 1 (mod 1000)`, so the last three digits of `3^k` depend only on `k % 100`. -/
theorem OMA.solution : OMA.R_oeis_a131614_R1_H1_R1.H1 := by
  intro k hk _ hr
  have h3 : 3 ^ k % 1000 = 3 ^ (k % 100) % 1000 := by
    conv_lhs => rw [← Nat.div_add_mod k 100, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hb : 1000 ≤ 3 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 7 ≤ k))
  generalize 3 ^ k = x at *
  rw [Nat.digits_def' (by norm_num) (by omega), Nat.digits_def' (by norm_num) (by omega),
    Nat.digits_def' (by norm_num) (by omega)]
  simp only [List.mem_cons]
  have := Nat.mod_lt k (by norm_num : 100 > 0)
  generalize k % 100 = r at *
  interval_cases r <;> simp at hr <;> omega
