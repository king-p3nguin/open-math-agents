import OMAReductions.R_oeis_a379724_R1_H1_R1
import Mathlib

-- Step oeis-a379724.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a379724.R1.H1.R1
-- H1 := ∀ k : ℕ, 2 ≤ k → k.primeFactors.card ≤ 2 → OMA.S_oeis_a379724.sigma k = 2 * k - 1 → ∃ q : ℕ, k = 2 ^ q

private lemma sigma_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    OMA.S_oeis_a379724.sigma (a * b) = OMA.S_oeis_a379724.sigma a * OMA.S_oeis_a379724.sigma b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [Nat.coprime_zero_left] at h
    subst h
    simp [OMA.S_oeis_a379724.sigma]
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [Nat.coprime_zero_right] at h
    subst h
    simp [OMA.S_oeis_a379724.sigma]
  simp only [OMA.S_oeis_a379724.sigma]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_).symm
  · intro p hp
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    rw [Nat.mem_divisors]
    exact ⟨Nat.mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero ha0 hb0⟩
  · intro p hp q hq heq
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp hq
    have hp1q2 : Nat.Coprime p.1 q.2 := (h.coprime_dvd_left hp.1.1).coprime_dvd_right hq.2.1
    have hq1p2 : Nat.Coprime q.1 p.2 := (h.coprime_dvd_left hq.1.1).coprime_dvd_right hp.2.1
    have hp1_dvd_q1 : p.1 ∣ q.1 :=
      hp1q2.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p.1 p.2)
    have hq1_dvd_p1 : q.1 ∣ p.1 :=
      hq1p2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right q.1 q.2)
    have h1 : p.1 = q.1 := Nat.dvd_antisymm hp1_dvd_q1 hq1_dvd_p1
    have hp1_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hp.1.1 (Nat.pos_of_ne_zero ha0)
    have h2 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (h1 ▸ heq)
    exact Prod.ext h1 h2
  · intro d hd
    rw [Nat.mem_divisors] at hd
    refine ⟨(d.gcd a, d.gcd b), ?_, ?_⟩
    · rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right d a, ha0⟩, ⟨Nat.gcd_dvd_right d b, hb0⟩⟩
    · have hgcd := h.gcd_mul d
      rw [Nat.gcd_eq_left hd.1] at hgcd
      exact hgcd.symm
  · intro p _
    rfl

private lemma sigma_prime_pow_mul_sub_add_one {p : ℕ} (hp : p.Prime) (a : ℕ) :
    OMA.S_oeis_a379724.sigma (p ^ a) * (p - 1) + 1 = p ^ (a + 1) := by
  rw [OMA.S_oeis_a379724.sigma, Nat.sum_divisors_prime_pow hp]
  have hp1 : 1 ≤ p := hp.one_lt.le
  induction a with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one]
    omega
  | succ a ih =>
    rw [Finset.sum_range_succ, add_mul, add_assoc]
    have hstep : (∑ x ∈ Finset.range (a + 1), p ^ x) * (p - 1) +
        (p ^ (a + 1) * (p - 1) + 1) =
        ((∑ x ∈ Finset.range (a + 1), p ^ x) * (p - 1) + 1) + p ^ (a + 1) * (p - 1) := by ring
    rw [hstep, ih]
    calc p ^ (a + 1) + p ^ (a + 1) * (p - 1)
        = p ^ (a + 1) * (1 + (p - 1)) := by ring
      _ = p ^ (a + 1) * p := by rw [Nat.add_sub_cancel' hp1]
      _ = p ^ (a + 1 + 1) := by rw [← pow_succ]

private lemma card_two_sorted {S : Finset ℕ} (h : S.card = 2) :
    ∃ p q, p < q ∧ S = {p, q} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
  rcases lt_or_gt_of_ne hab with h1 | h1
  · exact ⟨a, b, h1, rfl⟩
  · exact ⟨b, a, h1, Finset.pair_comm a b⟩

theorem OMA.solution : OMA.R_oeis_a379724_R1_H1_R1.H1 := by
  intro k hk2 hcard hsig
  have hk0 : k ≠ 0 := by omega
  have hc0 : k.primeFactors.card ≠ 0 := by
    intro hc
    have hprod : k = ∏ p ∈ k.primeFactors, p ^ k.factorization p :=
      Nat.prod_primeFactors_pow_factorization hk0
    rw [Finset.card_eq_zero.mp hc, Finset.prod_empty] at hprod
    omega
  have hc12 : k.primeFactors.card = 1 ∨ k.primeFactors.card = 2 := by omega
  rcases hc12 with hc1 | hc2
  · obtain ⟨p, hset⟩ := Finset.card_eq_one.mp hc1
    have hpm : p ∈ k.primeFactors := by rw [hset]; simp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hpd : p ∣ k := Nat.dvd_of_mem_primeFactors hpm
    set a := k.factorization p
    have ha : 1 ≤ a := hp.factorization_pos_of_dvd hk0 hpd
    have hk_eq : k = p ^ a := by
      calc k = ∏ q ∈ k.primeFactors, q ^ k.factorization q :=
            Nat.prod_primeFactors_pow_factorization hk0
        _ = p ^ a := by rw [hset, Finset.prod_singleton]
    by_cases hp2 : p = 2
    · exact ⟨a, by rw [hk_eq, hp2]⟩
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hrel := sigma_prime_pow_mul_sub_add_one hp a
      rw [← hk_eq, hsig] at hrel
      have hp_le_k : p ≤ k := Nat.le_of_dvd (by omega) hpd
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hp3
      obtain ⟨d, hkd⟩ := Nat.exists_eq_add_of_le' hp_le_k
      rw [hkd, pow_succ, ← hk_eq, hkd] at hrel
      have hsub1 : 2 * (d + (c + 3)) - 1 = 2 * d + 2 * c + 5 := by omega
      have hsub2 : c + 3 - 1 = c + 2 := by omega
      rw [hsub1, hsub2] at hrel
      nlinarith
  · obtain ⟨p, q, hpq, hset⟩ := card_two_sorted hc2
    have hpm : p ∈ k.primeFactors := by rw [hset]; simp
    have hqm : q ∈ k.primeFactors := by rw [hset]; simp
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hpd : p ∣ k := Nat.dvd_of_mem_primeFactors hpm
    have hqd : q ∣ k := Nat.dvd_of_mem_primeFactors hqm
    set a := k.factorization p
    set b := k.factorization q
    have ha : 1 ≤ a := hp.factorization_pos_of_dvd hk0 hpd
    have hb : 1 ≤ b := hq.factorization_pos_of_dvd hk0 hqd
    have hne : p ≠ q := hpq.ne
    have hk_eq : k = p ^ a * q ^ b := by
      calc k = ∏ r ∈ k.primeFactors, r ^ k.factorization r :=
            Nat.prod_primeFactors_pow_factorization hk0
        _ = p ^ a * q ^ b := by rw [hset, Finset.prod_pair hne]
    have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
      Nat.Coprime.pow a b ((Nat.coprime_primes hp hq).mpr hne)
    have hsig_mul : OMA.S_oeis_a379724.sigma k =
        OMA.S_oeis_a379724.sigma (p ^ a) * OMA.S_oeis_a379724.sigma (q ^ b) := by
      rw [hk_eq]
      exact sigma_mul_coprime hcop
    by_cases hp2 : p = 2
    · subst hp2
      have hq3 : 3 ≤ q := by omega
      have h2_sig : OMA.S_oeis_a379724.sigma (2 ^ a) = 2 ^ (a + 1) - 1 := by
        have := sigma_prime_pow_mul_sub_add_one Nat.prime_two a
        omega
      set m := ∑ i ∈ Finset.range b, q ^ i
      have hq_sig : OMA.S_oeis_a379724.sigma (q ^ b) = m + q ^ b := by
        rw [OMA.S_oeis_a379724.sigma, Nat.sum_divisors_prime_pow hq, Finset.sum_range_succ]
      have hm_pos : 0 < m := by
        have h0 : 0 ∈ Finset.range b := Finset.mem_range.mpr (by omega)
        have h1 : q ^ 0 ≤ m := Finset.single_le_sum (f := fun i => q ^ i) (fun _ _ => Nat.zero_le _) h0
        simp only [pow_zero] at h1
        omega
      have hm_rel : m * (q - 1) + 1 = q ^ b := by
        have hrel := sigma_prime_pow_mul_sub_add_one hq b
        rw [hq_sig, add_mul, add_assoc] at hrel
        have hqb : q ^ b * (q - 1) + q ^ b = q ^ (b + 1) := by
          calc q ^ b * (q - 1) + q ^ b
              = q ^ b * ((q - 1) + 1) := by ring
            _ = q ^ b * q := by rw [Nat.sub_add_cancel hq.one_lt.le]
            _ = q ^ (b + 1) := by rw [← pow_succ]
        have h1 : q ^ b * (q - 1) + (m * (q - 1) + 1) = q ^ b * (q - 1) + q ^ b := by
          calc q ^ b * (q - 1) + (m * (q - 1) + 1)
              = m * (q - 1) + q ^ b * (q - 1) + 1 := by ring
            _ = q ^ (b + 1) := hrel
            _ = q ^ b * (q - 1) + q ^ b := hqb.symm
        exact Nat.add_left_cancel h1
      rw [hsig_mul, h2_sig, hq_sig] at hsig
      have hk2_eq : 2 * k - 1 = 2 ^ (a + 1) * q ^ b - 1 := by
        rw [hk_eq]
        have : 2 * (2 ^ a * q ^ b) = 2 ^ (a + 1) * q ^ b := by rw [pow_succ]; ring
        rw [this]
      rw [hk2_eq] at hsig
      set X : ℕ := 2 ^ (a + 1)
      set Q : ℕ := q ^ b
      have hX1 : 1 ≤ X := Nat.one_le_two_pow
      have hQ1 : 1 ≤ Q := one_le_pow₀ hq.one_lt.le
      have hXQ : (X - 1) * Q + Q = X * Q := by
        calc (X - 1) * Q + Q = ((X - 1) + 1) * Q := by ring
          _ = X * Q := by rw [Nat.sub_add_cancel hX1]
      have haddQ : (X - 1) * m + X * Q = X * Q + (Q - 1) := by
        calc (X - 1) * m + X * Q
            = (X - 1) * m + ((X - 1) * Q + Q) := by rw [hXQ]
          _ = (X - 1) * (m + Q) + Q := by ring
          _ = (X * Q - 1) + Q := by rw [hsig]
          _ = X * Q + (Q - 1) := by omega
      have hm_eq : (X - 1) * m = (q - 1) * m := by
        have h1 : (X - 1) * m = Q - 1 := by omega
        rw [h1, ← hm_rel]
        ring_nf
        omega
      have hXq : X - 1 = q - 1 := Nat.eq_of_mul_eq_mul_right hm_pos hm_eq
      have hq_eq : q = 2 ^ (a + 1) := by omega
      have h2_dvd_q : 2 ∣ q := by
        rw [hq_eq]
        exact dvd_pow_self 2 (by omega)
      rcases hq.eq_one_or_self_of_dvd 2 h2_dvd_q with h21 | h2q
      · omega
      · omega
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hq5 : 5 ≤ q := by
        have hq4 : 4 ≤ q := by omega
        by_contra hlt
        have hq4' : q = 4 := by omega
        subst hq4'
        exact absurd hq (by decide)
      set X : ℕ := p ^ a
      set Y : ℕ := q ^ b
      set Sp := OMA.S_oeis_a379724.sigma X
      set Sq := OMA.S_oeis_a379724.sigma Y
      have hX3 : 3 ≤ X := le_trans hp3 (Nat.le_self_pow (by omega) p)
      have hY5 : 5 ≤ Y := le_trans hq5 (Nat.le_self_pow (by omega) q)
      have hSp_rel : Sp * (p - 1) + 1 = X * p := by
        simpa [X, Sp, pow_succ] using sigma_prime_pow_mul_sub_add_one hp a
      have hSq_rel : Sq * (q - 1) + 1 = Y * q := by
        simpa [Y, Sq, pow_succ] using sigma_prime_pow_mul_sub_add_one hq b
      have hSp_lt : 2 * Sp < 3 * X := by
        obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hp3
        rw [show c + 3 - 1 = c + 2 by omega] at hSp_rel
        have hlt : 2 * Sp * (c + 2) < 3 * X * (c + 2) := by nlinarith
        exact Nat.lt_of_mul_lt_mul_right hlt
      have hSq_lt : 4 * Sq < 5 * Y := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hq5
        rw [show d + 5 - 1 = d + 4 by omega] at hSq_rel
        have hlt : 4 * Sq * (d + 4) < 5 * Y * (d + 4) := by nlinarith
        exact Nat.lt_of_mul_lt_mul_right hlt
      have hSq_pos : 0 < Sq := by
        have h1 : 1 ≤ Sq := by
          rw [show Sq = OMA.S_oeis_a379724.sigma Y from rfl, OMA.S_oeis_a379724.sigma,
            Nat.sum_divisors_prime_pow hq]
          have h0 : 0 ∈ Finset.range (b + 1) := Finset.mem_range.mpr (by omega)
          have := Finset.single_le_sum (f := fun i => q ^ i) (fun _ _ => Nat.zero_le _) h0
          simpa using this
        omega
      have hmul_lt : 8 * (Sp * Sq) < 15 * (X * Y) := by
        calc 8 * (Sp * Sq) = (2 * Sp) * (4 * Sq) := by ring
          _ < (3 * X) * (4 * Sq) := Nat.mul_lt_mul_of_pos_right hSp_lt (by omega)
          _ < (3 * X) * (5 * Y) := Nat.mul_lt_mul_of_pos_left hSq_lt (by omega)
          _ = 15 * (X * Y) := by ring
      have hk15 : 15 ≤ k := by
        rw [hk_eq]
        exact Nat.mul_le_mul hX3 hY5
      rw [← hsig_mul, hsig, ← hk_eq] at hmul_lt
      omega
