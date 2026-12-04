import OMAReductions.R_oeis_a037225_R1_H2_R1
import Mathlib

-- Step oeis-a037225.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a037225.R1.H2.R1
-- Credit: @king-p3nguin
-- H1 := ∀ n : ℕ, ¬ (∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ 2 * n + 1) →     (∃ d : ℕ, d ∣ 2 * n + 1 ∧ 1 < d ∧ d < 2 * n + 1) → (2 * n + 1).primeFactors.card ≤ 3 →     ¬ (2 * n + 1).totient ∣ 2 * n

private lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hpp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hpp (hs q hq)).mpr (fun h => hp (h ▸ hq))
    rw [Finset.prod_insert hp, Nat.totient_mul hcop, Nat.totient_prime hpp, ih hs,
      Finset.prod_insert hp]

private lemma prod_primeFactors_eq_self_of_sqfree {m : ℕ} (hm0 : m ≠ 0)
    (hsq : ¬ ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ m) :
    ∏ p ∈ m.primeFactors, p = m := by
  have hfac : ∀ p ∈ m.primeFactors, m.factorization p = 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hpos : 0 < m.factorization p := hpp.factorization_pos_of_dvd hm0 hpd
    have hle : m.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ m.factorization p := by omega
      have hdvd : p ^ 2 ∣ m := (Nat.pow_dvd_pow p h2).trans (Nat.ordProj_dvd m p)
      exact hsq ⟨p, hpp, hdvd⟩
    omega
  calc ∏ p ∈ m.primeFactors, p
      = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [hfac p hp, pow_one]
    _ = m := (Nat.prod_primeFactors_pow_factorization hm0).symm

private lemma card_two_sorted {S : Finset ℕ} (h : S.card = 2) :
    ∃ p q, p < q ∧ S = {p, q} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
  rcases lt_or_gt_of_ne hab with h1 | h1
  · exact ⟨a, b, h1, rfl⟩
  · exact ⟨b, a, h1, Finset.pair_comm a b⟩

private lemma card_three_sorted {S : Finset ℕ} (h : S.card = 3) :
    ∃ p q r, p < q ∧ q < r ∧ S = {p, q, r} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨a, b, c, h1, h3, rfl⟩
  · exact ⟨a, c, b, h2, h3, by ext x; simp; tauto⟩
  · omega
  · exact ⟨c, a, b, h2, h1, by ext x; simp; tauto⟩
  · exact ⟨b, a, c, h1, h2, by ext x; simp; tauto⟩
  · omega
  · exact ⟨b, c, a, h3, h2, by ext x; simp; tauto⟩
  · exact ⟨c, b, a, h3, h1, by ext x; simp; tauto⟩

theorem OMA.solution : OMA.R_oeis_a037225_R1_H2_R1.H1 := by
  intro n hsq hcomp hcard hdvd
  set m : ℕ := 2 * n + 1
  have hm0 : m ≠ 0 := by omega
  have hm1 : 1 < m := by
    obtain ⟨d, _, hd1, hdm⟩ := hcomp
    omega
  have hm_not_prime : ¬ m.Prime := by
    intro hp
    obtain ⟨d, hd, hd1, hdm⟩ := hcomp
    rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl <;> omega
  have hprod : ∏ p ∈ m.primeFactors, p = m := prod_primeFactors_eq_self_of_sqfree hm0 hsq
  have htot : m.totient = ∏ p ∈ m.primeFactors, (p - 1) := by
    conv_lhs => rw [← hprod]
    exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
  have hge3 : ∀ p ∈ m.primeFactors, 3 ≤ p ∧ p % 2 = 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp_odd : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
      · have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have h2m : 2 ∣ m := h2p.trans hpd
        omega
      · exact h1
    have := hpp.two_le
    omega
  have hc0 : m.primeFactors.card ≠ 0 := by
    intro hc
    rw [Finset.card_eq_zero.mp hc, Finset.prod_empty] at hprod
    omega
  have hc1 : m.primeFactors.card ≠ 1 := by
    intro hc
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    rw [hp, Finset.prod_singleton] at hprod
    have hmem : p ∈ m.primeFactors := hp ▸ Finset.mem_singleton_self p
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hmem
    rw [← hprod] at hm_not_prime
    exact hm_not_prime hpp
  have hc23 : m.primeFactors.card = 2 ∨ m.primeFactors.card = 3 := by omega
  rcases hc23 with hc2 | hc3
  · obtain ⟨p, q, hpq, hset⟩ := card_two_sorted hc2
    have hpm : p ∈ m.primeFactors := by rw [hset]; simp
    have hqm : q ∈ m.primeFactors := by rw [hset]; simp
    obtain ⟨hp3, hp_odd⟩ := hge3 p hpm
    obtain ⟨hq3, hq_odd⟩ := hge3 q hqm
    have hq5 : 5 ≤ q := by omega
    have hne : p ≠ q := hpq.ne
    have hm_eq : m = p * q := by
      rw [← hprod, hset, Finset.prod_pair hne]
    have htot_eq : m.totient = (p - 1) * (q - 1) := by
      rw [htot, hset, Finset.prod_pair hne]
    rw [htot_eq] at hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hm_sub : 2 * n = p * q - 1 := by omega
    rw [hm_sub] at hk
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hp3
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq5
    rw [show a + 3 - 1 = a + 2 by omega, show b + 5 - 1 = b + 4 by omega] at hk
    have hmul : (a + 3) * (b + 5) = a * b + 5 * a + 3 * b + 15 := by ring
    have hphi : (a + 2) * (b + 4) = a * b + 4 * a + 2 * b + 8 := by ring
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [hmul] at hk
      omega
    have hk1 : k ≠ 1 := by
      rintro rfl
      rw [hmul, hphi] at hk
      omega
    have hk2 : 2 ≤ k := by omega
    have h_le : 2 * ((a + 2) * (b + 4)) ≤ (a + 3) * (b + 5) - 1 := by
      calc 2 * ((a + 2) * (b + 4))
          ≤ k * ((a + 2) * (b + 4)) := Nat.mul_le_mul_right _ hk2
        _ = (a + 3) * (b + 5) - 1 := by rw [mul_comm, ← hk]
    rw [hmul, hphi] at h_le
    omega
  · obtain ⟨p, q, r, hpq, hqr, hset⟩ := card_three_sorted hc3
    have hpm : p ∈ m.primeFactors := by rw [hset]; simp
    have hqm : q ∈ m.primeFactors := by rw [hset]; simp
    have hrm : r ∈ m.primeFactors := by rw [hset]; simp
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hrm
    obtain ⟨hp3, hp_odd⟩ := hge3 p hpm
    obtain ⟨hq3, hq_odd⟩ := hge3 q hqm
    obtain ⟨hr3, hr_odd⟩ := hge3 r hrm
    have hq5 : 5 ≤ q := by omega
    have hr7 : 7 ≤ r := by omega
    have hne1 : p ≠ q := hpq.ne
    have hne2 : p ≠ r := (hpq.trans hqr).ne
    have hne3 : q ≠ r := hqr.ne
    have hm_eq : m = p * q * r := by
      rw [← hprod, hset, Finset.prod_insert (by simp [hne1, hne2]), Finset.prod_pair hne3]
      ring
    have htot_eq : m.totient = (p - 1) * (q - 1) * (r - 1) := by
      rw [htot, hset, Finset.prod_insert (by simp [hne1, hne2]), Finset.prod_pair hne3]
      ring
    rw [htot_eq] at hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hm_sub : 2 * n = p * q * r - 1 := by omega
    rw [hm_sub] at hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      have : 105 ≤ p * q * r := Nat.mul_le_mul (Nat.mul_le_mul hp3 hq5) hr7
      omega
    have hk1 : k ≠ 1 := by
      rintro rfl
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hp3
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq5
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hr7
      rw [show a + 3 - 1 = a + 2 by omega, show b + 5 - 1 = b + 4 by omega,
        show c + 7 - 1 = c + 6 by omega] at hk
      have hmul : (a + 3) * (b + 5) * (c + 7) =
          a * b * c + 7 * (a * b) + 5 * (a * c) + 3 * (b * c) + 35 * a + 21 * b + 15 * c + 105 := by
        ring
      have hphi : (a + 2) * (b + 4) * (c + 6) =
          a * b * c + 6 * (a * b) + 4 * (a * c) + 2 * (b * c) + 24 * a + 12 * b + 8 * c + 48 := by
        ring
      rw [hmul, hphi] at hk
      omega
    have hk2 : 2 ≤ k := by omega
    by_cases hp5 : 5 ≤ p
    · have hq7 : 7 ≤ q := by omega
      have hr9 : 9 ≤ r := by omega
      have h_le : 2 * ((p - 1) * (q - 1) * (r - 1)) ≤ p * q * r - 1 := by
        calc 2 * ((p - 1) * (q - 1) * (r - 1))
            ≤ k * ((p - 1) * (q - 1) * (r - 1)) := Nat.mul_le_mul_right _ hk2
          _ = p * q * r - 1 := by rw [mul_comm, ← hk]
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hp5
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq7
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hr9
      rw [show a + 5 - 1 = a + 4 by omega, show b + 7 - 1 = b + 6 by omega,
        show c + 9 - 1 = c + 8 by omega] at h_le
      have hmul : (a + 5) * (b + 7) * (c + 9) =
          a * b * c + 9 * (a * b) + 7 * (a * c) + 5 * (b * c) + 63 * a + 45 * b + 35 * c + 315 := by
        ring
      have hphi : 2 * ((a + 4) * (b + 6) * (c + 8)) =
          2 * (a * b * c) + 16 * (a * b) + 12 * (a * c) + 8 * (b * c) + 96 * a + 64 * b + 48 * c + 384 := by
        ring
      rw [hmul, hphi] at h_le
      omega
    · have hp_eq3 : p = 3 := by omega
      subst hp_eq3
      have hk_lt3 : k < 3 := by
        by_contra hk3
        have hk3' : 3 ≤ k := by omega
        have h_le : 3 * ((3 - 1) * (q - 1) * (r - 1)) ≤ 3 * q * r - 1 := by
          calc 3 * ((3 - 1) * (q - 1) * (r - 1))
              ≤ k * ((3 - 1) * (q - 1) * (r - 1)) := Nat.mul_le_mul_right _ hk3'
            _ = 3 * q * r - 1 := by rw [mul_comm, ← hk]
        obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq5
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hr7
        rw [show (3 - 1 : ℕ) = 2 by omega, show b + 5 - 1 = b + 4 by omega,
          show c + 7 - 1 = c + 6 by omega] at h_le
        have hmul : 3 * (b + 5) * (c + 7) = 3 * (b * c) + 21 * b + 15 * c + 105 := by ring
        have hphi : 3 * (2 * (b + 4) * (c + 6)) = 6 * (b * c) + 36 * b + 24 * c + 144 := by ring
        rw [hmul, hphi] at h_le
        omega
      have hk_eq2 : k = 2 := by omega
      subst hk_eq2
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hq5
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hr7
      rw [show (3 - 1 : ℕ) = 2 by omega, show b + 5 - 1 = b + 4 by omega,
        show c + 7 - 1 = c + 6 by omega] at hk
      have hmul : 3 * (b + 5) * (c + 7) = 3 * (b * c) + 21 * b + 15 * c + 105 := by ring
      have hphi : 2 * (b + 4) * (c + 6) * 2 = 4 * (b * c) + 24 * b + 16 * c + 96 := by ring
      rw [hmul, hphi] at hk
      have hbc : b * c + 3 * b + c = 8 := by omega
      match b with
      | 0 =>
        have hc8 : c = 8 := by omega
        subst hc8
        exact absurd hr_prime (by decide)
      | 1 => omega
      | 2 => omega
      | b + 3 =>
        have : 3 * (b + 3) ≤ (b + 3) * c + 3 * (b + 3) + c := by omega
        omega
