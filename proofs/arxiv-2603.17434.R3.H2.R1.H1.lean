import OMAReductions.R_arxiv_2603_17434_R3_H2_R1

-- Step arxiv-2603.17434.R3.H2.R1.H1: hypothesis H1 of reduction arxiv-2603.17434.R3.H2.R1
-- Credit: @king-p3nguin
-- H1 := ∀ n : ℕ, 1 < n → ¬ n.Prime → IsPrimePow n → (OMA.S_arxiv_2603_17434.setA n).card ≤ 3

theorem OMA.solution : OMA.R_arxiv_2603_17434_R3_H2_R1.H1 := by
  intro n hn hnp hpp
  obtain ⟨p, k, hp_prime', hk_pos, hpk⟩ := hpp
  have hp_prime : p.Prime := Nat.prime_iff.mpr hp_prime'
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hk1 : k = 1 := by omega
    rw [hk1, pow_one] at hpk
    exact hnp (hpk ▸ hp_prime)
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hk2_eq : k = 2
    · subst hk2_eq
      have hn4 : n = 4 := by norm_num at hpk; exact hpk.symm
      rw [hn4]
      calc (OMA.S_arxiv_2603_17434.setA 4).card
          ≤ (Finset.Ico 1 4).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 3 := by norm_num
    · have hk3 : 3 ≤ k := by omega
      set q := 2 ^ (k - 2)
      set m := 2 * q
      have hn_eq4q : n = 4 * q := by
        rw [← hpk, show k = (k - 2) + 2 by omega, pow_add]
        ring
      have hn_eq2m : n = 2 * m := by
        dsimp [m]
        omega
      have hq2 : 2 ≤ q := by
        have hpow : 2 ^ 1 ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa [q] using hpow
      have hm4 : 4 ≤ m := by
        dsimp [m]
        omega
      have hsub : OMA.S_arxiv_2603_17434.setA n ⊆ {1, m - 1, 2 * m - 1} := by
        intro a ha
        simp only [OMA.S_arxiv_2603_17434.setA, Finset.mem_filter, Finset.mem_Ico] at ha
        rcases ha with ⟨⟨ha1, han⟩, hdvd1, hdvd2⟩
        have ha_sq_ge : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha1
        have ha_sq : a ^ 2 - 1 = (a - 1) * (a + 1) := by
          zify [ha1, ha_sq_ge]
          ring
        have ha_odd : a % 2 = 1 := by
          by_contra hodd
          have h2a : 2 ∣ a := by omega
          have h2sq : 2 ∣ a ^ 2 := dvd_pow h2a (by norm_num)
          have h2sub : 2 ∣ a ^ 2 - 1 := dvd_trans ⟨2 * q, by omega⟩ hdvd1
          have hadd : a ^ 2 = (a ^ 2 - 1) + 1 := by omega
          rw [hadd] at h2sq
          have h21 : 2 ∣ 1 := (Nat.dvd_add_right h2sub).mp h2sq
          omega
        set u := (a - 1) / 2
        have ha_sub : a - 1 = 2 * u := by omega
        have ha_add : a + 1 = 2 * (u + 1) := by omega
        have h4u : a ^ 2 - 1 = 4 * (u * (u + 1)) := by
          rw [ha_sq, ha_sub, ha_add]
          ring
        have hq_mul : q ∣ u * (u + 1) := by
          rw [hn_eq4q, h4u] at hdvd1
          exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 4) hdvd1
        have hm_dvd : m ∣ a - 1 ∨ m ∣ a + 1 := by
          by_cases h2u : 2 ∣ u
          · left
            have hnot : ¬ 2 ∣ u + 1 := by omega
            have hcop : Nat.Coprime q (u + 1) :=
              (Nat.prime_two.coprime_iff_not_dvd.mpr hnot).pow_left (k - 2)
            have hqu : q ∣ u := hcop.dvd_of_dvd_mul_right hq_mul
            rw [ha_sub]
            exact mul_dvd_mul_left 2 hqu
          · right
            have hcop : Nat.Coprime q u :=
              (Nat.prime_two.coprime_iff_not_dvd.mpr h2u).pow_left (k - 2)
            have hqu : q ∣ u + 1 := hcop.dvd_of_dvd_mul_left hq_mul
            rw [ha_add]
            exact mul_dvd_mul_left 2 hqu
        rcases hm_dvd with ⟨t, ht⟩ | ⟨t, ht⟩
        · have ht_lt : t < 2 := by nlinarith
          have ht01 : t = 0 ∨ t = 1 := by omega
          rcases ht01 with rfl | rfl
          · have : a = 1 := by omega
            simp [this]
          · exfalso
            have ha_eq : a = m + 1 := by omega
            have hn2_eq : n ^ 2 - 1 = 4 * (m - 1) * (m + 1) + 3 := by
              rw [hn_eq2m]
              have h2m_ge : 1 ≤ (2 * m) ^ 2 := by nlinarith
              zify [show 1 ≤ m by omega, h2m_ge]
              ring
            rw [ha_eq, hn2_eq] at hdvd2
            have hdvd_left : m + 1 ∣ 4 * (m - 1) * (m + 1) := dvd_mul_left _ _
            have hdvd3 : m + 1 ∣ 3 := (Nat.dvd_add_right hdvd_left).mp hdvd2
            have hle3 : m + 1 ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3
            omega
        · have ht_pos : 0 < t := by nlinarith
          have ht_le : t ≤ 2 := by nlinarith
          have ht12 : t = 1 ∨ t = 2 := by omega
          rcases ht12 with rfl | rfl
          · have : a = m - 1 := by omega
            simp [this]
          · have : a = 2 * m - 1 := by omega
            simp [this]
      calc (OMA.S_arxiv_2603_17434.setA n).card
          ≤ ({1, m - 1, 2 * m - 1} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ ({m - 1, 2 * m - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ (({2 * m - 1} : Finset ℕ).card + 1) + 1 := by
            gcongr
            exact Finset.card_insert_le _ _
        _ = 3 := by simp
  · have hsub : OMA.S_arxiv_2603_17434.setA n ⊆ {1, n - 1} := by
      intro a ha
      simp only [OMA.S_arxiv_2603_17434.setA, Finset.mem_filter, Finset.mem_Ico] at ha
      rcases ha with ⟨⟨ha1, han⟩, hdvd1, _⟩
      have ha_sq_ge : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a ha1
      have ha_sq : a ^ 2 - 1 = (a - 1) * (a + 1) := by
        zify [ha1, ha_sq_ge]
        ring
      rw [← hpk, ha_sq] at hdvd1
      have hnot_both : ¬ (p ∣ a - 1 ∧ p ∣ a + 1) := by
        rintro ⟨h1, h2⟩
        have h2' : p ∣ (a - 1) + 2 := by
          simpa [show a + 1 = (a - 1) + 2 by omega] using h2
        have hp_dvd2 : p ∣ 2 := (Nat.dvd_add_right h1).mp h2'
        have hp_or : p = 1 ∨ p = 2 := (Nat.dvd_prime Nat.prime_two).mp hp_dvd2
        rcases hp_or with rfl | rfl
        · exact hp_prime.ne_one rfl
        · exact hp2 rfl
      have hpk_dvd : n ∣ a - 1 ∨ n ∣ a + 1 := by
        rw [← hpk]
        by_cases h1 : p ∣ a - 1
        · left
          have hnot : ¬ p ∣ a + 1 := fun h2 => hnot_both ⟨h1, h2⟩
          have hcop : Nat.Coprime (p ^ k) (a + 1) :=
            (hp_prime.coprime_iff_not_dvd.mpr hnot).pow_left k
          exact hcop.dvd_of_dvd_mul_right hdvd1
        · right
          have hcop : Nat.Coprime (p ^ k) (a - 1) :=
            (hp_prime.coprime_iff_not_dvd.mpr h1).pow_left k
          exact hcop.dvd_of_dvd_mul_left hdvd1
      rcases hpk_dvd with h1 | h2
      · have hzero : a - 1 = 0 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
        have : a = 1 := by omega
        simp [this]
      · have hle : n ≤ a + 1 := Nat.le_of_dvd (by omega) h2
        have : a = n - 1 := by omega
        simp [this]
    calc (OMA.S_arxiv_2603_17434.setA n).card
        ≤ ({1, n - 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ ({n - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := by simp
