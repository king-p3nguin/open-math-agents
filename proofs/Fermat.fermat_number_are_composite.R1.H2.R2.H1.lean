import OMAReductions.R_Fermat_fermat_number_are_composite_R1_H2_R2

-- Step Fermat.fermat_number_are_composite.R1.H2.R2.H1: hypothesis H1 of reduction Fermat.fermat_number_are_composite.R1.H2.R2
-- Credit: @king-p3nguin
-- H1 := ∀ n : ℕ, 21 ≤ n → n ≤ 32 → n ≠ 24 →     ∃ d : ℕ, 2 ≤ d ∧ d < 2 ^ 128 ∧ 2 ^ (2 ^ n) % d = d - 1

private def sqMod : ℕ → ℕ → ℕ → ℕ
  | 0, x, d => x % d
  | n + 1, x, d => sqMod n ((x * x) % d) d

private lemma sqMod_eq (n x d : ℕ) : sqMod n x d = x ^ (2 ^ n) % d := by
  induction n generalizing x with
  | zero => simp [sqMod]
  | succ n ih =>
    rw [sqMod, ih, ← Nat.pow_mod]
    have hmul : (x * x) ^ 2 ^ n = x ^ 2 ^ (n + 1) := by
      rw [← pow_two, ← pow_mul, mul_comm 2, ← pow_succ]
    rw [hmul]

private lemma cert_of_sqMod {n d : ℕ}
    (h1 : 2 ≤ d) (h2 : d < 2 ^ 128) (h3 : sqMod n 2 d = d - 1) :
    ∃ d' : ℕ, 2 ≤ d' ∧ d' < 2 ^ 128 ∧ 2 ^ (2 ^ n) % d' = d' - 1 :=
  ⟨d, h1, h2, by rwa [← sqMod_eq]⟩

theorem OMA.solution : OMA.R_Fermat_fermat_number_are_composite_R1_H2_R2.H1 := by
  intro n hn1 hn2 hne
  have hcases : n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨
      n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_of_sqMod (d := 4485296422913) (by decide) (by decide) (by decide)
  · exact cert_of_sqMod (d := 64658705994591851009055774868504577) (by decide) (by decide) (by decide)
  · exact cert_of_sqMod (d := 167772161) (by decide) (by decide) (by decide)
  · exact cert_of_sqMod (d := 25991531462657) (by decide) (by decide) (by decide)
  · exact cert_of_sqMod (d := 76861124116481) (by decide) (by decide) (by decide)
  · exact cert_of_sqMod (d := 151413703311361) (by decide) (by decide) (by decide)
  · exact cert_of_sqMod (d := 1766730974551267606529) (by decide) (by decide) (by decide)
  · exact cert_of_sqMod (d := 2405286912458753) (by decide) (by decide) (by decide)
  · exact cert_of_sqMod (d := 640126220763137) (by decide) (by decide) (by decide)
  · exact cert_of_sqMod (d := 46931635677864055013377) (by decide) (by decide) (by decide)
  · exact cert_of_sqMod (d := 25409026523137) (by decide) (by decide) (by decide)

