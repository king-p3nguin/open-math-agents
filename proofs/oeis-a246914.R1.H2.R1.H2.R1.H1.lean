import OMAReductions.R_oeis_a246914_R1_H2_R1_H2_R1

-- Step oeis-a246914.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a246914.R1.H2.R1.H2.R1
-- Credit: @king-p3nguin
-- H1 := ∀ p k : ℕ, p.Prime → 5 ≤ k → k % 4 = 3 → (2 * p + 1).primeFactors.card ≤ 4 →     ArithmeticFunction.sigma 1 (2 * p + 1) ≠ p * k + 3

namespace OMA.R_oeis_a246914_R1_H2_R1_H2_R1_H1

lemma sigma_prime_pow_mul_pred (q e : ℕ) (hq : q.Prime) :
    ArithmeticFunction.sigma 1 (q ^ e) * (q - 1) < q ^ e * q := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hmain : (∑ i ∈ Finset.range (e + 1), q ^ i) * (q - 1) + 1 = q ^ (e + 1) := by
    induction e with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, pow_one]
      omega
    | succ e ih =>
      rw [Finset.sum_range_succ, add_mul]
      have hsub : q ^ (e + 1) + q ^ (e + 1) * (q - 1) = q ^ (e + 1 + 1) := by
        calc
          q ^ (e + 1) + q ^ (e + 1) * (q - 1)
              = q ^ (e + 1) * (1 + (q - 1)) := by ring
          _ = q ^ (e + 1) * q := by rw [Nat.add_sub_cancel' hq1]
          _ = q ^ (e + 1 + 1) := by rw [← pow_succ]
      omega
  have hpow : 1 < q ^ (e + 1) := one_lt_pow₀ hq.one_lt (Nat.succ_ne_zero e)
  rw [← pow_succ]
  omega

private lemma finset_prod_le_prod_nat {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma sigma_mul_pred_lt {n : ℕ} (hn : 1 < n) :
    ArithmeticFunction.sigma 1 n * (∏ q ∈ n.primeFactors, (q - 1)) <
      n * (∏ q ∈ n.primeFactors, q) := by
  have hn0 : n ≠ 0 := by omega
  have hfac : n = ∏ q ∈ n.primeFactors, q ^ (n.factorization q) :=
    Nat.prod_primeFactors_pow_factorization hn0
  have hcop : Set.Pairwise (n.primeFactors : Set ℕ)
      (fun a b => Nat.Coprime (a ^ n.factorization a) (b ^ n.factorization b)) := by
    intro a ha b hb hab
    have hpa : a.Prime := Nat.prime_of_mem_primeFactors ha
    have hpb : b.Prime := Nat.prime_of_mem_primeFactors hb
    exact (hpa.coprime_iff_not_dvd.mpr fun h => by
      rcases (Nat.dvd_prime hpb).mp h with rfl | rfl
      · exact hpa.ne_one rfl
      · exact hab rfl).pow _ _
  have hsig : ArithmeticFunction.sigma 1 n =
      ∏ q ∈ n.primeFactors, ArithmeticFunction.sigma 1 (q ^ (n.factorization q)) := by
    conv_lhs => rw [hfac]
    exact ArithmeticFunction.isMultiplicative_sigma.map_prod
      (fun q => q ^ n.factorization q) n.primeFactors hcop
  rw [hsig, ← Finset.prod_mul_distrib]
  conv_rhs => arg 1; rw [hfac]
  rw [← Finset.prod_mul_distrib]
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  let a := hne.choose
  have ha : a ∈ n.primeFactors := hne.choose_spec
  rw [← Finset.mul_prod_erase n.primeFactors
        (fun q => ArithmeticFunction.sigma 1 (q ^ n.factorization q) * (q - 1)) ha,
      ← Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q * q) ha]
  have ha_lt : ArithmeticFunction.sigma 1 (a ^ n.factorization a) * (a - 1) <
      a ^ n.factorization a * a :=
    sigma_prime_pow_mul_pred a (n.factorization a) (Nat.prime_of_mem_primeFactors ha)
  have hrest_le :
      ∏ q ∈ n.primeFactors.erase a,
        ArithmeticFunction.sigma 1 (q ^ n.factorization q) * (q - 1) ≤
      ∏ q ∈ n.primeFactors.erase a, (q ^ n.factorization q * q) :=
    finset_prod_le_prod_nat _ _ _ fun q hq =>
      (sigma_prime_pow_mul_pred q (n.factorization q)
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq))).le
  have hrest_pos : 0 < ∏ q ∈ n.primeFactors.erase a, (q ^ n.factorization q * q) := by
    refine Finset.prod_pos fun q hq => ?_
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    exact Nat.mul_pos (pow_pos hqp.pos _) hqp.pos
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_left _ hrest_le)
    (Nat.mul_lt_mul_of_pos_right ha_lt hrest_pos)

lemma prod_step {S : Finset ℕ} {m A B a_coeff b_coeff : ℕ}
    (hS : ∀ q ∈ S, m ≤ q ∧ q % 2 = 1)
    (hne : S.Nonempty)
    (ha_bound : ∀ a, m ≤ a → a_coeff * a ≤ b_coeff * (a - 1))
    (ih : ∀ S' : Finset ℕ, (∀ q ∈ S', m + 2 ≤ q ∧ q % 2 = 1) → S'.card < S.card →
      A * (∏ q ∈ S', q) ≤ B * (∏ q ∈ S', (q - 1))) :
    (a_coeff * A) * (∏ q ∈ S, q) ≤ (b_coeff * B) * (∏ q ∈ S, (q - 1)) := by
  let a := S.min' hne
  have ha_mem : a ∈ S := S.min'_mem hne
  have ha_prop : m ≤ a ∧ a % 2 = 1 := hS a ha_mem
  have ha_ineq : a_coeff * a ≤ b_coeff * (a - 1) := ha_bound a ha_prop.1
  let S' := S.erase a
  have hS' : ∀ q ∈ S', m + 2 ≤ q ∧ q % 2 = 1 := by
    intro q hq
    have hq_mem : q ∈ S := Finset.mem_of_mem_erase hq
    have hq_ne : q ≠ a := Finset.ne_of_mem_erase hq
    have hle : a ≤ q := S.min'_le q hq_mem
    have hq_prop := hS q hq_mem
    exact ⟨by omega, hq_prop.2⟩
  have hcard' : S'.card < S.card := Finset.card_erase_lt_of_mem ha_mem
  have hrest := ih S' hS' hcard'
  have hmul := Nat.mul_le_mul ha_ineq hrest
  have hp1 : ∏ q ∈ S, q = a * ∏ q ∈ S', q := (Finset.mul_prod_erase S id ha_mem).symm
  have hp2 : ∏ q ∈ S, (q - 1) = (a - 1) * ∏ q ∈ S', (q - 1) :=
    (Finset.mul_prod_erase S (fun q => q - 1) ha_mem).symm
  rw [hp1, hp2]
  calc
    (a_coeff * A) * (a * ∏ q ∈ S', q)
        = (a_coeff * a) * (A * ∏ q ∈ S', q) := by ring
    _ ≤ (b_coeff * (a - 1)) * (B * ∏ q ∈ S', (q - 1)) := hmul
    _ = (b_coeff * B) * ((a - 1) * ∏ q ∈ S', (q - 1)) := by ring

lemma prod_card_one (S : Finset ℕ) (hS : ∀ q ∈ S, 9 ≤ q ∧ q % 2 = 1) (hcard : S.card ≤ 1) :
    8 * (∏ q ∈ S, q) ≤ 9 * (∏ q ∈ S, (q - 1)) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have h := prod_step hS hne (A := 1) (B := 1) (a_coeff := 8) (b_coeff := 9)
      (fun a ha => by omega)
      (fun S' _ hcard' => by
        have h0 : S' = ∅ := Finset.card_eq_zero.mp (by omega)
        subst h0
        simp)
    simpa using h

lemma prod_card_two (S : Finset ℕ) (hS : ∀ q ∈ S, 7 ≤ q ∧ q % 2 = 1) (hcard : S.card ≤ 2) :
    48 * (∏ q ∈ S, q) ≤ 63 * (∏ q ∈ S, (q - 1)) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact prod_step hS hne (A := 8) (B := 9) (a_coeff := 6) (b_coeff := 7)
      (fun a ha => by omega)
      (fun S' hS' hcard' => prod_card_one S' hS' (by omega))

lemma prod_card_three (S : Finset ℕ) (hS : ∀ q ∈ S, 5 ≤ q ∧ q % 2 = 1) (hcard : S.card ≤ 3) :
    192 * (∏ q ∈ S, q) ≤ 315 * (∏ q ∈ S, (q - 1)) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact prod_step hS hne (A := 48) (B := 63) (a_coeff := 4) (b_coeff := 5)
      (fun a ha => by omega)
      (fun S' hS' hcard' => prod_card_two S' hS' (by omega))

lemma prod_odd_ge_three_le (S : Finset ℕ) (hS : ∀ q ∈ S, 3 ≤ q ∧ q % 2 = 1)
    (hcard : S.card ≤ 4) :
    2 * (∏ q ∈ S, q) ≤ 5 * (∏ q ∈ S, (q - 1)) := by
  have hmain : 384 * (∏ q ∈ S, q) ≤ 945 * (∏ q ∈ S, (q - 1)) := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · exact prod_step hS hne (A := 192) (B := 315) (a_coeff := 2) (b_coeff := 3)
        (fun a ha => by omega)
        (fun S' hS' hcard' => prod_card_three S' hS' (by omega))
  omega

end OMA.R_oeis_a246914_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a246914_R1_H2_R1_H2_R1.H1 := by
  intro p k hp hk _hk4 hcard heq
  set N := 2 * p + 1
  have hp2 : 2 ≤ p := hp.two_le
  have hN1 : 1 < N := by omega
  have hS : ∀ q ∈ N.primeFactors, 3 ≤ q ∧ q % 2 = 1 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have hqodd : q % 2 = 1 := by
      rcases hqp.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hq2 : 2 ≤ q := hqp.two_le
    exact ⟨by omega, hqodd⟩
  have hpk : 5 * p ≤ p * k := by
    rw [Nat.mul_comm 5 p]
    exact Nat.mul_le_mul_left p hk
  have hlow : 5 * N < 2 * ArithmeticFunction.sigma 1 N := by
    rw [heq]
    dsimp [N]
    omega
  have hprod_pos : 0 < ∏ q ∈ N.primeFactors, (q - 1) := by
    refine Finset.prod_pos fun q hq => ?_
    have := (hS q hq).1
    omega
  have hup1 : 2 * ArithmeticFunction.sigma 1 N * (∏ q ∈ N.primeFactors, (q - 1)) <
      2 * N * (∏ q ∈ N.primeFactors, q) := by
    have h := OMA.R_oeis_a246914_R1_H2_R1_H2_R1_H1.sigma_mul_pred_lt hN1
    nlinarith
  have hup2 : 2 * (∏ q ∈ N.primeFactors, q) ≤ 5 * (∏ q ∈ N.primeFactors, (q - 1)) :=
    OMA.R_oeis_a246914_R1_H2_R1_H2_R1_H1.prod_odd_ge_three_le N.primeFactors hS hcard
  have hup3 : 2 * N * (∏ q ∈ N.primeFactors, q) ≤ 5 * N * (∏ q ∈ N.primeFactors, (q - 1)) := by
    calc
      2 * N * (∏ q ∈ N.primeFactors, q)
          = N * (2 * (∏ q ∈ N.primeFactors, q)) := by ring
      _ ≤ N * (5 * (∏ q ∈ N.primeFactors, (q - 1))) := Nat.mul_le_mul_left N hup2
      _ = 5 * N * (∏ q ∈ N.primeFactors, (q - 1)) := by ring
  have hlow' : 5 * N * (∏ q ∈ N.primeFactors, (q - 1)) <
      2 * ArithmeticFunction.sigma 1 N * (∏ q ∈ N.primeFactors, (q - 1)) :=
    Nat.mul_lt_mul_of_pos_right hlow hprod_pos
  omega
