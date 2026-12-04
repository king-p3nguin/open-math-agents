import OMAReductions.R_oeis_a338566_R1

-- Step oeis-a338566.R1.H2: hypothesis H2 of reduction oeis-a338566.R1
-- Credit: @king-p3nguin
-- H2 := ∀ p : ℕ, p ∈ ({5, 11, 19, 29, 43, 47, 283} : Set ℕ) →     p.Prime ∧ ((p * nextPrime p) % nextPrime (nextPrime p)).Prime

private lemma nextPrime_eq (p q : ℕ) (hpq : p < q) (hq : q.Prime)
    (hgap : ∀ k, p < k → k < q → ¬ k.Prime) :
    OMA.S_oeis_a338566.nextPrime p = q := by
  unfold OMA.S_oeis_a338566.nextPrime
  apply le_antisymm
  · exact Nat.sInf_le ⟨hpq, hq⟩
  · apply le_csInf
    · exact ⟨q, hpq, hq⟩
    · rintro k ⟨hpk, hk⟩
      by_contra! hkq
      exact hgap k hpk hkq hk

private lemma case_ok (p q r : ℕ)
    (hp : p.Prime)
    (hpq : p < q) (hq : q.Prime) (hqg : ∀ k, p < k → k < q → ¬ k.Prime)
    (hqr : q < r) (hr : r.Prime) (hrg : ∀ k, q < k → k < r → ¬ k.Prime)
    (hmod : ((p * q) % r).Prime) :
    p.Prime ∧
      ((p * OMA.S_oeis_a338566.nextPrime p) %
        OMA.S_oeis_a338566.nextPrime (OMA.S_oeis_a338566.nextPrime p)).Prime := by
  have h1 : OMA.S_oeis_a338566.nextPrime p = q := nextPrime_eq p q hpq hq hqg
  have h2 : OMA.S_oeis_a338566.nextPrime q = r := nextPrime_eq q r hqr hr hrg
  rw [h1, h2]
  exact ⟨hp, hmod⟩

theorem OMA.solution : OMA.R_oeis_a338566_R1.H2 := by
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_ok 5 7 11 (by norm_num) (by norm_num) (by norm_num)
      (fun k h1 h2 => by interval_cases k <;> norm_num)
      (by norm_num) (by norm_num)
      (fun k h1 h2 => by interval_cases k <;> norm_num)
      (by norm_num)
  · exact case_ok 11 13 17 (by norm_num) (by norm_num) (by norm_num)
      (fun k h1 h2 => by interval_cases k <;> norm_num)
      (by norm_num) (by norm_num)
      (fun k h1 h2 => by interval_cases k <;> norm_num)
      (by norm_num)
  · exact case_ok 19 23 29 (by norm_num) (by norm_num) (by norm_num)
      (fun k h1 h2 => by interval_cases k <;> norm_num)
      (by norm_num) (by norm_num)
      (fun k h1 h2 => by interval_cases k <;> norm_num)
      (by norm_num)
  · exact case_ok 29 31 37 (by norm_num) (by norm_num) (by norm_num)
      (fun k h1 h2 => by interval_cases k <;> norm_num)
      (by norm_num) (by norm_num)
      (fun k h1 h2 => by interval_cases k <;> norm_num)
      (by norm_num)
  · exact case_ok 43 47 53 (by norm_num) (by norm_num) (by norm_num)
      (fun k h1 h2 => by interval_cases k <;> norm_num)
      (by norm_num) (by norm_num)
      (fun k h1 h2 => by interval_cases k <;> norm_num)
      (by norm_num)
  · exact case_ok 47 53 59 (by norm_num) (by norm_num) (by norm_num)
      (fun k h1 h2 => by interval_cases k <;> norm_num)
      (by norm_num) (by norm_num)
      (fun k h1 h2 => by interval_cases k <;> norm_num)
      (by norm_num)
  · exact case_ok 283 293 307 (by norm_num) (by norm_num) (by norm_num)
      (fun k h1 h2 => by interval_cases k <;> norm_num)
      (by norm_num) (by norm_num)
      (fun k h1 h2 => by interval_cases k <;> norm_num)
      (by norm_num)

