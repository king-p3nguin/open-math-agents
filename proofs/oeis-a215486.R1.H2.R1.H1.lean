import OMAReductions.R_oeis_a215486_R1_H2_R1
import Mathlib

-- Step oeis-a215486.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a215486.R1.H2.R1
-- H1 := ∀ n : ℕ, 3 ≤ n → Odd n → ¬ n.Prime → Squarefree n → n.primeFactors.card ≤ 3 → (n - 1) % Nat.totient n ≠ 0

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

private lemma prod_primeFactors_eq_self_of_sqfree {n : ℕ} (hn0 : n ≠ 0)
    (hsq : ¬ ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have hfac : ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p := hpp.factorization_pos_of_dvd hn0 hpd
    have hle : n.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ n.factorization p := by omega
      have hdvd : p ^ 2 ∣ n := (Nat.pow_dvd_pow p h2).trans (Nat.ordProj_dvd n p)
      exact hsq ⟨p, hpp, hdvd⟩
    omega
  calc ∏ p ∈ n.primeFactors, p
      = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [hfac p hp, pow_one]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn0).symm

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

theorem OMA.solution : OMA.R_oeis_a215486_R1_H2_R1.H1 := by
  intro n hn3 ho hnp hsq hcard hmod
  have hn1 : 1 < n := by omega
  have hdvd : Nat.totient n ∣ n - 1 := Nat.dvd_iff_mod_eq_zero.mpr hmod
  have hn0 : n ≠ 0 := by omega
  have hn_odd : n % 2 = 1 := Nat.odd_iff.mp ho
  have hnsq : ¬ ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n := by
    rintro ⟨p, hp, hpd⟩
    have hunit : IsUnit p := hsq p (by simpa [sq] using hpd)
    exact hp.ne_one (Nat.isUnit_iff.mp hunit)
  have hprod : ∏ p ∈ n.primeFactors, p = n := prod_primeFactors_eq_self_of_sqfree hn0 hnsq
  have htot : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
    conv_lhs => rw [← hprod]
    exact totient_prod_primes fun p hp => Nat.prime_of_mem_primeFactors hp
  have hge3 : ∀ p ∈ n.primeFactors, 3 ≤ p ∧ p % 2 = 1 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp_odd : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
      · have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
        have h2n : 2 ∣ n := h2p.trans hpd
        omega
      · exact h1
    have := hpp.two_le
    omega
  have hc0 : n.primeFactors.card ≠ 0 := by
    intro hc
    rw [Finset.card_eq_zero.mp hc, Finset.prod_empty] at hprod
    omega
  have hc1 : n.primeFactors.card ≠ 1 := by
    intro hc
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    rw [hp, Finset.prod_singleton] at hprod
    have hmem : p ∈ n.primeFactors := hp ▸ Finset.mem_singleton_self p
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hmem
    rw [← hprod] at hnp
    exact hnp hpp
  have hc23 : n.primeFactors.card = 2 ∨ n.primeFactors.card = 3 := by omega
  rcases hc23 with hc2 | hc3
  · obtain ⟨p, q, hpq, hset⟩ := card_two_sorted hc2
    have hpm : p ∈ n.primeFactors := by rw [hset]; simp
    have hqm : q ∈ n.primeFactors := by rw [hset]; simp
    obtain ⟨hp3, hp_odd⟩ := hge3 p hpm
    obtain ⟨hq3, hq_odd⟩ := hge3 q hqm
    have hq5 : 5 ≤ q := by omega
    have hne : p ≠ q := hpq.ne
    have hn_eq : n = p * q := by
      rw [← hprod, hset, Finset.prod_pair hne]
    have htot_eq : n.totient = (p - 1) * (q - 1) := by
      rw [htot, hset, Finset.prod_pair hne]
    rw [htot_eq] at hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hn_sub : n - 1 = p * q - 1 := by rw [hn_eq]
    rw [hn_sub] at hk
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
    have hpm : p ∈ n.primeFactors := by rw [hset]; simp
    have hqm : q ∈ n.primeFactors := by rw [hset]; simp
    have hrm : r ∈ n.primeFactors := by rw [hset]; simp
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hrm
    obtain ⟨hp3, hp_odd⟩ := hge3 p hpm
    obtain ⟨hq3, hq_odd⟩ := hge3 q hqm
    obtain ⟨hr3, hr_odd⟩ := hge3 r hrm
    have hq5 : 5 ≤ q := by omega
    have hr7 : 7 ≤ r := by omega
    have hne1 : p ≠ q := hpq.ne
    have hne2 : p ≠ r := (hpq.trans hqr).ne
    have hne3 : q ≠ r := hqr.ne
    have hn_eq : n = p * q * r := by
      rw [← hprod, hset, Finset.prod_insert (by simp [hne1, hne2]), Finset.prod_pair hne3]
      ring
    have htot_eq : n.totient = (p - 1) * (q - 1) * (r - 1) := by
      rw [htot, hset, Finset.prod_insert (by simp [hne1, hne2]), Finset.prod_pair hne3]
      ring
    rw [htot_eq] at hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hn_sub : n - 1 = p * q * r - 1 := by rw [hn_eq]
    rw [hn_sub] at hk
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
