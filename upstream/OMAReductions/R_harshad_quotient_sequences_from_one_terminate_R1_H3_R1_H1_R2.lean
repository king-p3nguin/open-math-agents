import OMAReductions.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1

-- Reduction harshad-quotient-sequences-from-one-terminate.R1.H3.R1.H1.R2 of step harshad-quotient-sequences-from-one-terminate.R1.H3.R1.H1
-- Credit: @Cube-Oakley

/-!
# Finite certificates and borrow counts for six Harshad trees

We count edges from 1 as in Peet et al., arXiv 2612.12178, Conjecture 7.1.
The following parts are unconditional.

* For each base, survives gives a finite path, checked one edge at a time.
* The exit lemmas check ten small residue trees by full coverage. They
  force the entire factor b−1 in the multipliers of sufficiently late
  steps in the odd bases, and the factor 3 in base 16. The last_exception
  theorems show the final possible failure of these divisibilities at
  steps 30, 11, 25, 28, 10 and 2 in bases 7, 11, 13, 15, 16 and 17.
* last_branch16 checks a 926-edge path in the 1 mod 5 class and proves
  that no multiplier in that class can extend it. The multiplier 19989
  does extend it outside the class.
* Removing trailing zeros commutes with extension and never identifies
  distinct paths. When b−1 divides the multiplier, the digit sum test
  becomes a count of borrows in the subtraction bz − z.

H1 asks only for uniqueness at level 926 in the restricted tree. It
implies that 927 is sharp for factor 15. H2 asks for four fixed empty
levels in the normalized searches. Combined with the paths, these give
exact heights for bases 7, 13, 15 and 17. H3 and H4 ask for closed
sets excluding one power of b−1. They need no proposed depth cutoff.
These four hypotheses remain open here.

The path checker packs successive multipliers in 20-bit slots, earliest
at the low end. Each checkpoint is the old endpoint times the product of
the block. The kernel verifies the check and the endpoint. For a fast
digit sum, separate adjacent digits into binary slots by a reciprocal
multiplication and a mask, then add pairs repeatedly. The lemmas below
prove the conversion, the summation, and the coverage bounds.

Credit for the residue thresholds, the paths for 7 and 17, the restricted
path for 16, and earlier lower bounds goes to @PythonProgrammer77.
Those data seeded the searches for long paths in bases 11 and 16.
The empty depths proposed for bases 13 and 15 come from independent
exhaustive computations from 1. Those computations are outside Lean.
https://github.com/PythonProgrammer77/open-math-agents/tree/23756ba05bdfe5136a9f99e26f123fefb549c955/supplements/2026-12-28/harshad
-/

namespace OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H1_R2

open OMA.S_harshad_quotient_sequences_from_one_terminate

lemma step_pos {b : ℕ} {a : ℕ → ℕ} (h : IsInfiniteHarshadSeq b a) (i : ℕ) :
    0 < a i := by
  by_contra! hle
  exact (h i).1 (by simpa [Nat.eq_zero_of_le_zero hle] using (h i).2)

lemma step_two {b : ℕ} {a : ℕ → ℕ} (h : IsInfiniteHarshadSeq b a) (i : ℕ) :
    2 ≤ digitSum b (a (i + 1)) := by
  by_contra! hlt
  have hpos := step_pos h (i + 1)
  have hne := (h i).1
  have he := (h i).2
  interval_cases hs : digitSum b (a (i + 1)) <;> simp at he <;> omega

lemma digit_mod {b : ℕ} (hb : 3 ≤ b) (m : ℕ) :
    m ≡ digitSum b m [MOD b - 1] := by
  apply Nat.modEq_digits_sum
  rw [Nat.mod_eq_sub_mod (by omega : b - 1 ≤ b),
    show b - (b - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < b - 1)]

/-- For a finite chain only the first N equalities are required.
Every multiplier is at least two. Values assigned beyond N are irrelevant. -/
lemma earlier_one {b p : ℕ} (hb : 3 ≤ b) (hp : p ∣ b - 1) {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1)))
    {i j : ℕ} (hij : i ≤ j) (hjN : j ≤ N) (hj : a j ≡ 1 [MOD p]) :
    a i ≡ 1 [MOD p] := by
  induction j, hij using Nat.le_induction with
  | base => exact hj
  | succ j _ ih =>
    have hm := (digit_mod hb (a (j + 1))).of_dvd hp
    have he := (hm.symm.trans hj).mul_left (a j)
    rw [← (h j (by omega)).2, mul_one] at he
    exact ih (by omega) (he.symm.trans hj)

lemma force_power {b p e : ℕ} (hb : 3 ≤ b) (hp : p.Prime) (hp1 : p ∣ b - 1)
    (he : p ^ e ∣ b - 1) {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1)))
    (h0 : a 0 = 1) {d : ℕ} (hd : ¬ a d ≡ 1 [MOD p]) {j : ℕ}
    (hj : d ≤ j) (hjN : j < N) :
    p ^ e ∣ digitSum b (a (j + 1)) := by
  have ha : 1 ≤ a j := by
    clear hj
    induction j with
    | zero => simp [h0]
    | succ i ih =>
      obtain ⟨hk, hmul⟩ := h i (by omega)
      rw [hmul]
      exact (ih (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hc : p.Coprime (a j - 1) := by
    exact hp.coprime_iff_not_dvd.mpr fun hdiv =>
      hd (earlier_one hb hp1 h hj hjN.le ((Nat.modEq_iff_dvd' ha).mpr hdiv).symm)
  have hm := (digit_mod hb (a (j + 1))).of_dvd he
  let k := digitSum b (a (j + 1))
  have hm' : k ≡ a j * k [MOD p ^ e] := by
    rw [show a j * k = a (j + 1) from (h j hjN).2.symm]
    exact hm.symm
  have hdiv := (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left k ha)).mp hm'
  apply (hc.pow_left e).dvd_of_dvd_mul_left
  rw [Nat.sub_mul, one_mul]
  exact hdiv

/-- Four extra digits suffice for a multiplier of a parent of at most 62 digits. -/
lemma small_multiplier {b L x k : ℕ} (hb : 7 ≤ b) (hu : b ≤ 17) (hl : L ≤ 62)
    (hx : x < b ^ L) (hk : 0 < k) (he : digitSum b (x * k) = k) :
    k ≤ (b - 1) * (L + 4) ∧ x * k < b ^ (L + 4) := by
  let j := Nat.log b k
  have h1 : b ^ j ≤ k := Nat.pow_log_le_self _ hk.ne'
  have h2 : k < b ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have hm : x * k < b ^ (L + (j + 1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx h2
  have hs : k ≤ (b - 1) * (L + (j + 1)) := by
    have hd := (Nat.digits_length_le_iff (by omega : 1 < b) (x * k)).2 hm
    have hsum : digitSum b (x * k) ≤ (Nat.digits b (x * k)).length * (b - 1) := by
      exact List.sum_le_card_nsmul _ _ fun i hi =>
        Nat.le_sub_one_of_lt (Nat.digits_lt_base (by omega : 1 < b) hi)
    rw [he, mul_comm] at hsum
    exact hsum.trans (Nat.mul_le_mul_left _ hd)
  have hfast (t : ℕ) (ht : 4 ≤ t) : 16 * (62 + (t + 1)) < 7 ^ t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t _ ih => rw [pow_succ]; omega
  have hj : j < 4 := by
    by_contra! h
    have hlow := (hfast j h).trans_le ((Nat.pow_le_pow_left hb j).trans h1)
    exact hlow.not_ge (hs.trans (Nat.mul_le_mul (by omega) (by omega)))
  exact ⟨hs.trans (Nat.mul_le_mul_left _ (by omega)),
    hm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))⟩

lemma eval_digits {b : ℕ} (hb : 2 ≤ b) (l n : ℕ) (hn : n < b ^ l) :
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
      (fun _ f x => if x < b then x else x % b + f (x / b)) l n = digitSum b n := by
  induction l generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [show n = 0 by omega, digitSum, Nat.digits_zero, List.sum_nil]
    rfl
  | succ l ih =>
    rw [pow_succ] at hn
    change (if n < b then n else n % b + _) = _
    split
    · next h =>
      by_cases hn0 : n = 0
      · simp [hn0, digitSum]
      simp [digitSum, Nat.digits_of_lt b n hn0 h]
    · next h =>
      rw [ih _ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hn)]
      unfold digitSum
      rw [Nat.digits_def' (by omega) (by omega : 0 < n), List.sum_cons]

lemma next_remainder {b p : ℕ} (hb : 7 ≤ b) (hp : 1 < p) (hd : p ∣ b - 1)
    {a : ℕ → ℕ} (i : ℕ) (h : 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1)))
    (h1 : a (i + 1) ≡ 1 [MOD p]) (L : ℕ) (hu : b ≤ 17) (hl : L ≤ 62)
    (hx : a i < b ^ L) :
    ∃ r < b - 1, r % p = 1 ∧ a i * r % (b - 1) = r ∧
      ∃ t < L + 4, t * (b - 1) + r = digitSum b (a (i + 1)) ∧
        a (i + 1) < b ^ (L + 4) := by
  let k := digitSum b (a (i + 1))
  let r := k % (b - 1)
  have hk : 2 ≤ k := h.1
  have he : a i * k = a (i + 1) := h.2.symm
  have hm : a (i + 1) ≡ k [MOD b - 1] := digit_mod (by omega) _
  have hr : r ≡ k [MOD b - 1] := Nat.mod_modEq _ _
  have hr1 : r % p = 1 := by
    have hr' : r ≡ 1 [MOD p] := ((hr.trans hm.symm).of_dvd hd).trans h1
    exact (show r % p = 1 % p from hr').trans (Nat.mod_eq_of_lt hp)
  have hrlt : r < b - 1 := Nat.mod_lt _ (by omega)
  have hr2 : a i * r ≡ r [MOD b - 1] := by
    apply (hr.mul_left (a i)).trans
    rw [he]
    exact hm.trans hr.symm
  have ht : k / (b - 1) * (b - 1) + r = k := by
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  obtain ⟨hbound, hsize⟩ := small_multiplier hb hu hl hx (by omega : 0 < k)
    (by rw [he])
  have hrpos : 0 < r := by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at hr1
  have htlt : k / (b - 1) < L + 4 := by
    by_contra! h0
    have h3 := Nat.mul_le_mul_right (b - 1) h0
    rw [mul_comm (b - 1)] at hbound
    omega
  rw [he] at hsize
  exact ⟨r, hrlt, hr1, (show a i * r % (b - 1) = r % (b - 1) from hr2).trans
    (Nat.mod_eq_of_lt hrlt), _, htlt, ht, hsize⟩

/-- Propagate a finite list for d steps under the condition that the final
residue is one. The test rejects a parent outside the claimed digit bound.
It loops over multiplier residues before taking the quotient. -/
lemma block {b p : ℕ} (hb : 7 ≤ b) (hu : b ≤ 17) (hp : 1 < p) (hd : p ∣ b - 1)
    (L d : ℕ) (hl : L ≤ 62) (src dst : List ℕ)
    (cert :
      let ds := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
        (fun _ f n => if n < b then n else n % b + f (n / b)) (L + 4)
      let advance := fun (f : ℕ → Bool) (n : ℕ) =>
        decide (n < b ^ L) && (List.range (b - 1)).all (fun r =>
          if r % p == 1 && n * r % (b - 1) == r then
            (List.range (L + 4)).all fun t =>
              let k := t * (b - 1) + r
              let m := n * k
              if 1 < k && ds m == k then f m else true
          else true)
      let check := Nat.rec (motive := fun _ => ℕ → Bool) (fun n => dst.contains n)
        (fun _ f => advance f)
      src.all (check d) = true)
    {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1)))
    (i : ℕ) (hi : a i ∈ src)
    (h1 : a (i + d) ≡ 1 [MOD p]) (hN : i + d ≤ N) : a (i + d) ∈ dst := by
  let ds := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ f n => if n < b then n else n % b + f (n / b)) (L + 4)
  let advance := fun (f : ℕ → Bool) (n : ℕ) =>
    decide (n < b ^ L) && (List.range (b - 1)).all (fun r =>
      if r % p == 1 && n * r % (b - 1) == r then
        (List.range (L + 4)).all fun t =>
          let k := t * (b - 1) + r
          let m := n * k
          if 1 < k && ds m == k then f m else true
      else true)
  let check := Nat.rec (motive := fun _ => ℕ → Bool) (fun n => dst.contains n)
    (fun _ f => advance f)
  change src.all (check d) = true at cert
  have htest := List.all_eq_true.mp cert _ hi
  clear cert hi
  induction d generalizing i with
  | zero =>
    change dst.contains (a i) = true at htest
    simpa using htest
  | succ d ih =>
    rw [show i + (d + 1) = i + 1 + d by omega] at h1 hN ⊢
    apply ih (i + 1) h1 hN
    change advance (check d) (a i) = true at htest
    unfold advance at htest
    obtain ⟨hsize, hrest⟩ := Bool.and_eq_true_iff.mp htest
    have hfirst : a (i + 1) ≡ 1 [MOD p] :=
      earlier_one (by omega) hd h (Nat.le_add_right _ _) hN h1
    have hiN : i < N := by omega
    obtain ⟨r, hr, hr1, hr2, t, ht, heq, hbound⟩ :=
      next_remainder hb hp hd i (h i hiN) hfirst L hu hl (of_decide_eq_true hsize)
    have hrow := List.all_eq_true.mp hrest r (List.mem_range.mpr hr)
    simp only [hr1, hr2, beq_self_eq_true, Bool.and_self, if_true] at hrow
    have hedge := List.all_eq_true.mp hrow t (List.mem_range.mpr ht)
    have hs : ds (a (i + 1)) = digitSum b (a (i + 1)) :=
      eval_digits (by omega) _ _ hbound
    have hlt : 1 < digitSum b (a (i + 1)) := (h i hiN).1
    simpa only [heq, ← (h i hiN).2, hs, hlt, decide_true, beq_self_eq_true, Bool.and_self,
      if_true] using hedge

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_17_2 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 17 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 17 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 2 ≤ N) : ¬ a 2 ≡ 1 [MOD 2] := by
  intro hr
  have hprev : a 0 ∈ ([1] : List ℕ) := by simp [h0]
  apply List.not_mem_nil
  exact block (b := 17) (p := 2) (by decide) (by decide) (by decide) (by decide)
    1 2 (by decide) _ [] (by decide +kernel) h 0 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_16_3 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 16 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 16 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 10 ≤ N) : ¬ a 10 ≡ 1 [MOD 3] := by
  intro hr
  have hprev : a 0 ∈ ([1] : List ℕ) := by simp [h0]
  apply List.not_mem_nil
  exact block (b := 16) (p := 3) (by decide) (by decide) (by decide) (by decide)
    11 10 (by decide) _ [] (by decide +kernel) h 0 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_11_2 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 11 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 11 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 12 ≤ N) : ¬ a 12 ≡ 1 [MOD 2] := by
  intro hr
  have hprev : a 0 ∈ ([1] : List ℕ) := by simp [h0]
  apply List.not_mem_nil
  exact block (b := 11) (p := 2) (by decide) (by decide) (by decide) (by decide)
    17 12 (by decide) _ [] (by decide +kernel) h 0 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_11_5 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 11 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 11 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 10 ≤ N) : ¬ a 10 ≡ 1 [MOD 5] := by
  intro hr
  have hprev : a 0 ∈ ([1] : List ℕ) := by simp [h0]
  apply List.not_mem_nil
  exact block (b := 11) (p := 5) (by decide) (by decide) (by decide) (by decide)
    13 10 (by decide) _ [] (by decide +kernel) h 0 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_7_3 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 7 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 7 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 5 ≤ N) : ¬ a 5 ≡ 1 [MOD 3] := by
  intro hr
  have hprev : a 0 ∈ ([1] : List ℕ) := by simp [h0]
  apply List.not_mem_nil
  exact block (b := 7) (p := 3) (by decide) (by decide) (by decide) (by decide)
    4 5 (by decide) _ [] (by decide +kernel) h 0 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_13_3 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 13 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 13 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 11 ≤ N) : ¬ a 11 ≡ 1 [MOD 3] := by
  intro hr
  have hprev : a 0 ∈ ([1] : List ℕ) := by simp [h0]
  apply List.not_mem_nil
  exact block (b := 13) (p := 3) (by decide) (by decide) (by decide) (by decide)
    14 11 (by decide) _ [] (by decide +kernel) h 0 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_15_7 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 15 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 15 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 10 ≤ N) : ¬ a 10 ≡ 1 [MOD 7] := by
  intro hr
  have hprev : a 0 ∈ ([1] : List ℕ) := by simp [h0]
  apply List.not_mem_nil
  exact block (b := 15) (p := 7) (by decide) (by decide) (by decide) (by decide)
    11 10 (by decide) _ [] (by decide +kernel) h 0 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_7_2_14 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 7 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 7 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 14 ≤ N) : a 14 ≡ 1 [MOD 2] →
    a 14 ∈ [791585964139595625, 867768673470323625, 950413309038925875, 1033057944607528125,
      1509853919041771875, 1684492130854157625, 1874808862435884375, 2133690032415266325,
      2358288983195820675, 3032085835537483725, 3062470585245946875, 4077999292722668775,
      4569724806265894275, 4936525459611651675, 5440148578887969375, 5913204977052140625,
      6346961305214980725, 9786090216011484375, 11846319735171796875, 22213644400376690625,
      24329229581364946875, 26444814762353203125] := by
  intro hr
  have hprev : a 0 ∈ ([1] : List ℕ) := by simp [h0]
  exact block (b := 7) (p := 2) (by decide) (by decide) (by decide) (by decide)
    21 14 (by decide) _ _ (by decide +kernel) h 0 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_7_2_18 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 7 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 7 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 18 ≤ N) : a 18 ≡ 1 [MOD 2] →
    a 18 ∈ [33174774692553635425659375, 35462690188591817179153125, 166649752422986042246911875,
      189635925170984117039589375, 239106166519936495397743125] := by
  intro hr
  have hprev := exit_7_2_14 h h0 (by omega)
    (earlier_one (by decide) (by decide) h (by decide : 14 ≤ 18) hN hr)
  exact block (b := 7) (p := 2) (by decide) (by decide) (by decide) (by decide)
    29 4 (by decide) _ _ (by decide +kernel) h 14 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_7_2_23 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 7 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 7 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 23 ≤ N) : a 23 ≡ 1 [MOD 2] →
    a 23 ∈ [2362257878335586553022826978149171875, 2632230207288225016225435775651934375,
      2708843976315325120647797731700015625, 2974326121002639035605872495148678125,
      3256085183651754437950383132043453125, 4022222873922755482174002692524265625,
      4367141189175373503308146519140729375] := by
  intro hr
  have hprev := exit_7_2_18 h h0 (by omega)
    (earlier_one (by decide) (by decide) h (by decide : 18 ≤ 23) hN hr)
  exact block (b := 7) (p := 2) (by decide) (by decide) (by decide) (by decide)
    41 5 (by decide) _ _ (by decide +kernel) h 18 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_7_2_28 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 7 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 7 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 28 ≤ N) : a 28 ≡ 1 [MOD 2] →
    a 28 ∈ [170910989150276154352900010862705944165107734375,
      258461493840215321625872875621315973796411796875] := by
  intro hr
  have hprev := exit_7_2_23 h h0 (by omega)
    (earlier_one (by decide) (by decide) h (by decide : 23 ≤ 28) hN hr)
  exact block (b := 7) (p := 2) (by decide) (by decide) (by decide) (by decide)
    54 5 (by decide) _ _ (by decide +kernel) h 23 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_7_2 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 7 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 7 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 31 ≤ N) : ¬ a 31 ≡ 1 [MOD 2] := by
  intro hr
  have hprev := exit_7_2_28 h h0 (by omega)
    (earlier_one (by decide) (by decide) h (by decide : 28 ≤ 31) hN hr)
  apply List.not_mem_nil
  exact block (b := 7) (p := 2) (by decide) (by decide) (by decide) (by decide)
    62 3 (by decide) _ [] (by decide +kernel) h 28 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_13_2_13 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 13 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 13 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 13 ≤ N) : a 13 ≡ 1 [MOD 2] →
    a 13 ∈ [219393933361819431435, 235619763209192387025, 238593199426933347315, 351709687028124619425,
      362852451868771816875, 380150887125209591655, 426040157450337772815,
      625974183504474252525, 638151188897874359565, 779962564208513106135,
      811448015653948105125] := by
  intro hr
  have hprev : a 0 ∈ ([1] : List ℕ) := by simp [h0]
  exact block (b := 13) (p := 2) (by decide) (by decide) (by decide) (by decide)
    17 13 (by decide) _ _ (by decide +kernel) h 0 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_13_2_18 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 13 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 13 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 18 ≤ N) : a 18 ≡ 1 [MOD 2] →
    a 18 ∈ [2682007295623266702498870337875, 3466985040683735005669271412375,
      4530985597122071765604082331175, 5398950413966257543765214569725,
      5415080347780036988160976444575, 5636104035444528293800199972925,
      5857127723109019599439423501275, 6520198786102493516357094086325,
      7434624119607531069663925710225, 8192044628692876469269169493075,
      8882144229428359184904062679225, 9163606473004631318422978200975,
      9230463610974569349017947490175, 9927102374066989677245717112075,
      10972060518705620169587371544925, 11149925734814323232113610597325,
      17459728511243113738377356997375, 19011704378909168292899788730475,
      21339668180408250124683436330125, 25876213024355178822518236780725,
      29297381805166283697652300579185, 30766926720154104585359438319135,
      34748057489848382990238775105545, 35041966472845947167780202653535,
      36110726411018907813385393737135, 38836064253359957459678631000315,
      42924071016871531929118486895085, 54629047647438860538198416166435,
      58751994639698397182590749462015] := by
  intro hr
  have hprev := exit_13_2_13 h h0 (by omega)
    (earlier_one (by decide) (by decide) h (by decide : 13 ≤ 18) hN hr)
  exact block (b := 13) (p := 2) (by decide) (by decide) (by decide) (by decide)
    27 5 (by decide) _ _ (by decide +kernel) h 13 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_13_2_20 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 13 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 13 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 20 ≤ N) : a 20 ≡ 1 [MOD 2] →
    a 20 ∈ [146208976160620220542705775762722725, 151165212640641244967882242737730275,
      156121449120662269393058709712737825, 166033922080704318243411643662752925,
      174488678428975477556947969678942275, 201327272250113995182836943232853925,
      207718614226308090268006370002150875, 271846339340508014722161939973380825,
      314996551934239445630441612985028575, 316157390686310258737458440827318125,
      749619844228499166248421095351922285, 826977892045367159988860329275190275,
      1013308544495286254250700120132271595, 1014218169489601233948602290620516375,
      1100505728760988137683852246367715695] := by
  intro hr
  have hprev := exit_13_2_18 h h0 (by omega)
    (earlier_one (by decide) (by decide) h (by decide : 18 ≤ 20) hN hr)
  exact block (b := 13) (p := 2) (by decide) (by decide) (by decide) (by decide)
    31 2 (by decide) _ _ (by decide +kernel) h 18 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_13_2_23 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 13 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 13 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 23 ≤ N) : a 23 ≡ 1 [MOD 2] →
    a 23 ∈ [1018432513299535405111168638123942599646375, 1107965041941252803362699946970003487527375,
      1206450823447141941439384386700670464196475, 1237787208471743030827420344796791774954825,
      1512851032576574815455735976973856613833675, 1584114541485090556267430341726752346908825,
      1591440696606526753920969014738732282084775, 1664322872699525521141730612193929680929525] := by
  intro hr
  have hprev := exit_13_2_20 h h0 (by omega)
    (earlier_one (by decide) (by decide) h (by decide : 20 ≤ 23) hN hr)
  exact block (b := 13) (p := 2) (by decide) (by decide) (by decide) (by decide)
    37 3 (by decide) _ _ (by decide +kernel) h 20 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_13_2 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 13 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 13 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 25 ≤ N) : ¬ a 25 ≡ 1 [MOD 2] := by
  intro hr
  have hprev := exit_13_2_23 h h0 (by omega)
    (earlier_one (by decide) (by decide) h (by decide : 23 ≤ 25) hN hr)
  apply List.not_mem_nil
  exact block (b := 13) (p := 2) (by decide) (by decide) (by decide) (by decide)
    41 2 (by decide) _ [] (by decide +kernel) h 23 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_15_2_14 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 15 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 15 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 14 ≤ N) : a 14 ≡ 1 [MOD 2] →
    a 14 ∈ [9788927644264388783625, 30623115892484852611875, 33617376113083371533925,
      38789280130480813308375, 63892673899135062856875, 93381600314120476483125,
      225274776183624933941175, 272598813038190077814375] := by
  intro hr
  have hprev : a 0 ∈ ([1] : List ℕ) := by simp [h0]
  exact block (b := 15) (p := 2) (by decide) (by decide) (by decide) (by decide)
    19 14 (by decide) _ _ (by decide +kernel) h 0 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_15_2_21 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 15 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 15 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 21 ≤ N) : a 21 ≡ 1 [MOD 2] →
    a 21 ∈ [48040933344995757990604535055973546875, 49584630926164596751521467484364940625,
      52359120671749610104725693264208423125, 53896337963222387773392899439527109375,
      56237574054842173816186855728223861875, 56912087686684358809484449200226546875,
      58582976046980856275427064608181640625, 62519752037337969817135763349851446875,
      62807199173141822551927192146862258125, 63211754401310207882374388231544140625,
      80688693209121379823224619088321193125, 92108556413337731485745537137392890625,
      132488947544944992969096380618425933875, 1141901746062951225629051212345106574375] := by
  intro hr
  have hprev := exit_15_2_14 h h0 (by omega)
    (earlier_one (by decide) (by decide) h (by decide : 14 ≤ 21) hN hr)
  exact block (b := 15) (p := 2) (by decide) (by decide) (by decide) (by decide)
    32 7 (by decide) _ _ (by decide +kernel) h 14 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_15_2_25 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 15 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 15 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 25 ≤ N) : a 25 ≡ 1 [MOD 2] →
    a 25 ∈ [89981749927545249500221773742323973094184328125,
      100023196416243546982629820565071950525493059375,
      105429855681986441414123324379400164067411603125,
      120188227501320011496538790582910065940736194375,
      141755969786568386092940432646019622336095546875,
      153343600605132428461101215571299049648525489375,
      161632443881085532702241821818396295575472813125,
      190517806812437259603186358740098819260289244375] := by
  intro hr
  have hprev := exit_15_2_21 h h0 (by omega)
    (earlier_one (by decide) (by decide) h (by decide : 21 ≤ 25) hN hr)
  exact block (b := 15) (p := 2) (by decide) (by decide) (by decide) (by decide)
    39 4 (by decide) _ _ (by decide +kernel) h 21 hprev hr hN

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma exit_15_2 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 15 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 15 (a (i + 1)))
    (h0 : a 0 = 1) (hN : 29 ≤ N) : ¬ a 29 ≡ 1 [MOD 2] := by
  intro hr
  have hprev := exit_15_2_25 h h0 (by omega)
    (earlier_one (by decide) (by decide) h (by decide : 25 ≤ 29) hN hr)
  apply List.not_mem_nil
  exact block (b := 15) (p := 2) (by decide) (by decide) (by decide) (by decide)
    47 4 (by decide) _ [] (by decide +kernel) h 25 hprev hr hN

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/oeis-a361831.R1.H1.R2.lean#L15-L25 (via LTS Wiki)
private theorem add_div_eq_with_borrow (u x d : ℕ) (hd : 0 < d) :
    u / d + x / d + (if (u + x) % d < x % d then 1 else 0) = (u + x) / d := by
  by_cases hcarry : d ≤ u % d + x % d
  · have hmod := Nat.add_mod_add_of_le_add_mod hcarry
    have hu := Nat.mod_lt u hd
    have hborrow : (u + x) % d < x % d := by omega
    rw [if_pos hborrow, Nat.add_div_eq_of_le_mod_add_mod hcarry hd]
  · have hlt : u % d + x % d < d := Nat.lt_of_not_ge hcarry
    have hmod := Nat.add_mod_of_add_mod_lt hlt
    have hborrow : ¬ (u + x) % d < x % d := by omega
    rw [if_neg hborrow, add_zero, Nat.add_div_eq_of_add_mod_lt hlt]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/oeis-a361831.R1.H1.R2.lean#L27-L37 (via LTS Wiki)
private theorem quotient_recurrence (b x i : ℕ) (hb : 1 < b) :
    ((b - 1) * x) / b ^ (i + 1) + x / b ^ (i + 1) +
      (if (b * x) % b ^ (i + 1) < x % b ^ (i + 1) then 1 else 0) = x / b ^ i := by
  have heq : (b - 1) * x + x = b * x := by
    calc
      (b - 1) * x + x = (b - 1) * x + 1 * x := by rw [Nat.one_mul]
      _ = (b - 1 + 1) * x := (Nat.add_mul _ _ _).symm
      _ = b * x := by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have h := add_div_eq_with_borrow ((b - 1) * x) x (b ^ (i + 1)) (Nat.pow_pos (by omega))
  rw [heq] at h
  rw [h, pow_succ, Nat.mul_comm (b ^ i) b, Nat.mul_div_mul_left _ _ (by omega : 0 < b)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/oeis-a361831.R1.H1.R2.lean#L39-L47 (via LTS Wiki)
private theorem sum_quotients_borrows (b x l : ℕ) (hb : 1 < b) :
    (∑ i ∈ range l, ((b - 1) * x) / b ^ (i + 1)) +
      (∑ i ∈ range l, if (b * x) % b ^ (i + 1) < x % b ^ (i + 1) then 1 else 0) + x / b ^ l = x := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ, sum_range_succ]
    have h := quotient_recurrence b x l hb
    omega

/- Adapted to a logarithmic cutoff so the test uses only natural arithmetic. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/456e47c07eb686d91aec171e3af6592e46404253/reductions/oeis-a361831.R1.H1.R2.lean#L69-L95 (via LTS Wiki)
lemma carry_count (b x : ℕ) (hb : 1 < b) :
    digitSum b ((b - 1) * x) = (b - 1) *
      ((range (Nat.log b ((b - 1) * x) + 1)).filter fun i =>
        (b * x) % b ^ (i + 1) < x % b ^ (i + 1)).card := by
  let y := (b - 1) * x
  let l := Nat.log b y + 1
  have hx : x < b ^ l :=
    (Nat.le_mul_of_pos_left x (by omega : 0 < b - 1)).trans_lt
      (Nat.lt_pow_succ_log_self hb y)
  have hcount := sum_quotients_borrows b x l hb
  rw [Nat.div_eq_of_lt hx, add_zero] at hcount
  have hm := congrArg ((b - 1) * ·) hcount
  have hq : (b - 1) * ∑ i ∈ range l, y / b ^ (i + 1) =
      y - digitSum b y := Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits y
  rw [Nat.mul_add, hq] at hm
  rw [Finset.card_filter]
  have hle : digitSum b y ≤ y := Nat.digit_sum_le b y
  exact Nat.add_left_cancel ((Nat.sub_add_cancel hle).trans hm.symm)

/-- Removing any number of trailing zeros preserves every admissible
multiplier, and normalizing after the product gives the same next state. -/
lemma strip_mul {b : ℕ} (hb : 1 < b) (n k : ℕ) :
    digitSum b (n.divMaxPow b * k) = digitSum b (n * k) ∧
    (n.divMaxPow b * k).divMaxPow b = (n * k).divMaxPow b := by
  have he : n * k = b ^ padicValNat b n * (n.divMaxPow b * k) := by
    rw [← mul_assoc, Nat.pow_padicValNat_mul_divMaxPow]
  rw [he, Nat.divMaxPow_base_pow_mul (by omega)]
  refine ⟨?_, rfl⟩
  rcases Nat.eq_zero_or_pos (n.divMaxPow b * k) with hz | hp
  · simp [hz]
  simp [digitSum, Nat.digits_base_pow_mul hb hp]

/-- The extra width needed by an admissible multiplier grows only
logarithmically in the width of the normalized parent. -/
lemma wide_multiplier {b L x k : ℕ} (hb : 7 ≤ b) (hl : 1 ≤ L)
    (hx : x < b ^ L) (hk : 0 < k) (he : digitSum b (x * k) = k) :
    k ≤ (b - 1) * (L + Nat.log b L + 3) := by
  let j := Nat.log b k
  have h1 : b ^ j ≤ k := Nat.pow_log_le_self _ hk.ne'
  have h2 : k < b ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have hm : x * k < b ^ (L + (j + 1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx h2
  have hs : k ≤ (b - 1) * (L + (j + 1)) := by
    have hd := (Nat.digits_length_le_iff (by omega : 1 < b) (x * k)).2 hm
    have hsum : digitSum b (x * k) ≤ (Nat.digits b (x * k)).length * (b - 1) := by
      exact List.sum_le_card_nsmul _ _ fun i hi =>
        Nat.le_sub_one_of_lt (Nat.digits_lt_base (by omega : 1 < b) hi)
    rw [he, mul_comm] at hsum
    exact hsum.trans (Nat.mul_le_mul_left _ hd)
  have hfast (t : ℕ) (ht : Nat.log b L + 3 ≤ t) : b * (L + (t + 1)) < b ^ t := by
    induction t, ht using Nat.le_induction with
    | base =>
      rw [show Nat.log b L + 3 = Nat.log b L + 1 + 1 + 1 by omega,
        pow_succ b (Nat.log b L + 1 + 1), mul_comm _ b]
      apply Nat.mul_lt_mul_of_pos_left _ (by omega)
      rw [pow_succ]
      have hlow := Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by omega : 1 < b) L).le hb
      change L * 7 ≤ b ^ (Nat.log b L + 1) * b at hlow
      have := Nat.log_le_self b L
      omega
    | succ t _ ih =>
      rw [pow_succ]
      have hlow := Nat.mul_le_mul ih.le hb
      have hbL : b ≤ b * (L + (t + 1)) := Nat.le_mul_of_pos_right b (by omega)
      rw [← Nat.add_assoc L, Nat.mul_add _ _ 1, mul_one]
      omega
  have hj : j < Nat.log b L + 3 := by
    by_contra! h
    exact (hfast j h).not_ge (h1.trans (hs.trans
      (Nat.mul_le_mul_right _ (Nat.sub_le _ _))))
  exact hs.trans (Nat.mul_le_mul_left _ (by omega))

/-- Multiplication by the same nonzero integer is cancellable even after
removal of trailing zeros, without any primality assumption on the base. -/
lemma strip_cancel {b k x y : ℕ} (hb : 1 < b) (hk : 0 < k)
    (he : (x * k).divMaxPow b = (y * k).divMaxPow b) :
    x.divMaxPow b = y.divMaxPow b := by
  let u := padicValNat b (x * k)
  let v := padicValNat b (y * k)
  have ht : b ^ v * x = b ^ u * y := by
    apply Nat.eq_of_mul_eq_mul_right hk
    rw [Nat.mul_assoc, Nat.mul_assoc]
    calc
      b ^ v * (x * k) = b ^ v * (b ^ u * (x * k).divMaxPow b) := by
        rw [show b ^ u * (x * k).divMaxPow b = x * k from Nat.pow_padicValNat_mul_divMaxPow _ _]
      _ = b ^ u * (b ^ v * (y * k).divMaxPow b) := by rw [he, mul_left_comm]
      _ = b ^ u * (y * k) := by
        rw [show b ^ v * (y * k).divMaxPow b = y * k from Nat.pow_padicValNat_mul_divMaxPow _ _]
  rw [← Nat.divMaxPow_base_pow_mul (by omega : b ≠ 0) x v,
    ← Nat.divMaxPow_base_pow_mul (by omega : b ≠ 0) y u, ht]

lemma strip_digit {b : ℕ} (hb : 1 < b) (x : ℕ) :
    digitSum b (x.divMaxPow b) = digitSum b x := by
  simpa only [mul_one] using (strip_mul hb x 1).1

/-- The normalized tree has no mergers, even across different depths.
The digit sum recovers the incoming edge. A root has digit sum one. -/
theorem unique_depth {b : ℕ} (hb : 1 < b) {a c : ℕ → ℕ} {N M : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1))) (h0 : a 0 = 1)
    (g : ∀ i < M, 2 ≤ digitSum b (c (i + 1)) ∧
      c (i + 1) = c i * digitSum b (c (i + 1))) (g0 : c 0 = 1)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ M)
    (he : (a i).divMaxPow b = (c j).divMaxPow b) :
    i = j ∧ ∀ u ≤ i, a u = c u := by
  have hroot : digitSum b 1 = 1 := by
    rw [digitSum, Nat.digits_of_lt _ _ (by decide) hb]
    rfl
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨rfl, fun u hu => by rw [show u = 0 by omega, h0, g0]⟩
    | succ j =>
      have hs := (g j hj).1
      rw [← strip_digit hb (c (j + 1)), ← he, strip_digit hb, h0, hroot] at hs
      omega
  | succ i ih =>
    cases j with
    | zero =>
      have hs := (h i hi).1
      rw [← strip_digit hb (a (i + 1)), he, strip_digit hb, g0, hroot] at hs
      omega
    | succ j =>
      have hm : digitSum b (a (i + 1)) = digitSum b (c (j + 1)) := by
        rw [← strip_digit hb (a (i + 1)), he, strip_digit hb]
      obtain ⟨hk, hmul⟩ := h i hi
      have hmul' := (g j hj).2
      rw [← hm] at hmul'
      rw [hmul, hmul'] at he
      have hp := strip_cancel hb (by omega) he
      obtain ⟨rfl, hprev⟩ := ih (by omega) (by omega : j ≤ M) hp
      refine ⟨rfl, fun u hu => ?_⟩
      rcases Nat.eq_or_lt_of_le hu with rfl | hlt
      · rw [hmul, hmul', hprev i le_rfl]
      exact hprev u (by omega)

/-- Pair adjacent digits in parallel when the radix is a power of two. -/
lemma mask_exact {b : ℕ} (hb : 1 < b) (m : ℕ) :
    (b + 1) * (((b * b) ^ m - 1) / (b + 1)) + 1 = (b * b) ^ m := by
  have h0 : (b + 1) ∣ b * b - 1 := by
    refine ⟨b - 1, ?_⟩
    rw [Nat.mul_sub, mul_one, add_mul, one_mul]
    omega
  have h := h0.trans (Nat.sub_one_dvd_pow_sub_one (b * b) m)
  rw [Nat.mul_div_cancel' h, Nat.sub_add_cancel (Nat.pow_pos (by positivity : 0 < b * b))]

lemma mask_rec {b : ℕ} (hb : 1 < b) (m : ℕ) :
    ((b * b) ^ (m + 1) - 1) / (b + 1) =
    b - 1 + b * b * (((b * b) ^ m - 1) / (b + 1)) := by
  have h := mask_exact hb (m + 1)
  conv_rhs at h => rw [pow_succ']
  have h' := congrArg (b * b * ·) (mask_exact hb m)
  rw [Nat.mul_add, mul_one] at h'
  have he : (b + 1) * (b - 1) + 1 = b * b := by
    have hsub : b - 1 + 1 = b := by omega
    nlinarith
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < b + 1)
  rw [Nat.mul_add, mul_left_comm (b + 1) (b * b)]
  omega

lemma mask_split {b w : ℕ} (hb : 1 < b) (hw : b = 2 ^ w) (n m : ℕ) :
    n &&& (b - 1 + b * b * m) = n % b + b * b * (n / (b * b) &&& m) := by
  have hp : 0 < b * b := by positivity
  have hl : b - 1 < b * b := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have hB : b * b = 2 ^ (w + w) := by rw [pow_add, hw]
  have hq : (n &&& (b - 1 + b * b * m)) / (b * b) = (n / (b * b) &&& m) := by
    rw [hB, Nat.and_div_two_pow, ← hB, Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hl, zero_add]
  have hr : (n &&& (b - 1 + b * b * m)) % (b * b) = n % b := by
    rw [hB, Nat.and_mod_two_pow, ← hB, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl,
      hw, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
  rw [← hq, ← hr, Nat.mod_add_div]

lemma digit_rec {b : ℕ} (hb : 1 < b) (n : ℕ) :
    digitSum b n = n % b + digitSum b (n / b) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  unfold digitSum
  rw [Nat.digits_def' hb h, List.sum_cons]

lemma pair_digits {b w : ℕ} (hb : 1 < b) (hw : b = 2 ^ w) (n m : ℕ)
    (hn : n < (b * b) ^ m) :
    let M := ((b * b) ^ m - 1) / (b + 1)
    let z := (n &&& M) + (n / b &&& M)
    z < (b * b) ^ m ∧ digitSum (b * b) z = digitSum b n := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero] at hn
    simp [show n = 0 by omega, digitSum]
  | succ m ih =>
    have hB : 1 < b * b := by nlinarith
    rw [pow_succ] at hn
    let q := n / (b * b)
    let M := ((b * b) ^ m - 1) / (b + 1)
    let z := (q &&& M) + (q / b &&& M)
    let r := n % b + n / b % b
    have hr : r < b * b := by
      have h0 := Nat.mod_lt n (by omega : 0 < b)
      have h1 := Nat.mod_lt (n / b) (by omega : 0 < b)
      unfold r
      nlinarith
    have hq : q < (b * b) ^ m := (Nat.div_lt_iff_lt_mul (by omega)).mpr hn
    obtain ⟨hlt, hsum⟩ : z < (b * b) ^ m ∧ digitSum (b * b) z = digitSum b q := ih q hq
    have hdiv : n / b / (b * b) = q / b := by
      unfold q
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm b (b * b)]
    have he :
        (n &&& (b - 1 + b * b * M)) + (n / b &&& (b - 1 + b * b * M)) = r + b * b * z := by
      rw [mask_split hb hw, mask_split hb hw, hdiv]
      change (n % b + b * b * (q &&& M)) + (n / b % b + b * b * (q / b &&& M)) = _
      unfold r z
      ring
    dsimp only
    rw [mask_rec hb, he]
    constructor
    · rw [pow_succ']
      have hu := Nat.mul_le_mul_left (b * b) hlt
      rw [Nat.mul_succ] at hu
      omega
    · rw [digit_rec hB, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add, hsum,
        digit_rec hb n, digit_rec hb (n / b), Nat.div_div_eq_div_mul, ← add_assoc]

lemma reduce_pairs {b w : ℕ} (hb : 1 < b) (hw : b = 2 ^ w) (n d : ℕ)
    (hn : n < b ^ (2 ^ d)) :
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ x => x)
      (fun _ f b D x =>
        let M := D / (b + 1)
        f (b * b) D ((x &&& M) + (x / b &&& M)))
      d b (b ^ (2 ^ d) - 1) n = digitSum b n := by
  induction d generalizing b w n with
  | zero =>
    rw [pow_zero, pow_one] at hn
    change n = digitSum b n
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h, digitSum]
    simp [digitSum, Nat.digits_of_lt _ _ (by omega) hn]
  | succ d ih =>
    have hpow : b ^ (2 ^ (d + 1)) = (b * b) ^ (2 ^ d) := by
      rw [pow_succ' 2 d, pow_mul, pow_two]
    rw [hpow] at hn ⊢
    have hb' : 1 < b * b := by nlinarith
    have hw' : b * b = 2 ^ (w + w) := by rw [pow_add, hw]
    obtain ⟨h1, h2⟩ := pair_digits hb hw n (2 ^ d) hn
    exact (ih hb' hw' _ h1).trans h2

/-- Consecutive multipliers are packed as five hexadecimal digits each.
The final test uses the kernel, and each step rechecks its width bound. -/
lemma path_cert (d l x y p last : ℕ)
    (cert : let D := 16 ^ (2 ^ d)
    let ds := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ x => x)
      (fun _ f b D x =>
        let M := D / (b + 1)
        f (b * b) D ((x &&& M) + (x / b &&& M)))
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun z _ => decide (last = 0 ∨ z = last))
      (fun _ f x y =>
        let k := y % 1048576
        let z := x * k
        decide (1 < k) && decide (k % p = 1 % p) && decide (z < D) && (ds d 16 (D - 1) z == k) &&
          f z (y / 1048576)) l x y = true) :
    ∃ a : ℕ → ℕ, a 0 = x ∧ (∀ i < l, 2 ≤ digitSum 16 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 16 (a (i + 1))) ∧
      (∀ i < l, digitSum 16 (a (i + 1)) % p = 1 % p) ∧ (last = 0 ∨ a l = last) := by
  let D := 16 ^ (2 ^ d)
  let ds := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ x => x)
      (fun _ f b D x =>
        let M := D / (b + 1)
        f (b * b) D ((x &&& M) + (x / b &&& M)))
  let check := Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun z _ => decide (last = 0 ∨ z = last))
      (fun _ f x y =>
        let k := y % 1048576
        let z := x * k
        decide (1 < k) && decide (k % p = 1 % p) && decide (z < D) && (ds d 16 (D - 1) z == k) &&
          f z (y / 1048576))
  change check l x y = true at cert
  induction l generalizing x y with
  | zero =>
    change decide (last = 0 ∨ x = last) = true at cert
    exact ⟨fun _ => x, rfl, fun i hi => by omega, fun i hi => by omega, of_decide_eq_true cert⟩
  | succ l ih =>
    let k := y % 1048576
    let z := x * k
    change (decide (1 < k) && decide (k % p = 1 % p) && decide (z < D) && (ds d 16 (D - 1) z == k) &&
      check l z (y / 1048576)) = true at cert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cert
    obtain ⟨⟨⟨⟨hpos, hr⟩, hlt⟩, heq⟩, htail⟩ := cert
    have hd : digitSum 16 z = k :=
      (reduce_pairs (by decide : 1 < 16) (by decide : 16 = 2 ^ 4) z d hlt).symm.trans heq
    obtain ⟨a, ha, h, hm, ht⟩ := ih _ _ htail
    refine ⟨fun i => Nat.casesOn (motive := fun _ => ℕ) i x a, rfl, ?_, ?_, ht⟩
    · intro i hi
      cases i with
      | zero =>
        change 2 ≤ digitSum 16 (a 0) ∧ a 0 = x * digitSum 16 (a 0)
        rw [ha, hd]
        exact ⟨hpos, rfl⟩
      | succ i => exact h i (by omega)
    · intro i hi
      cases i with
      | zero =>
        change digitSum 16 (a 0) % p = 1 % p
        rwa [ha, hd]
      | succ i => exact hm i (by omega)

lemma product_width16 {x y l m n : ℕ} (hx : x < 16 ^ l) (hy : y < 16 ^ m)
    (h : l + m ≤ n) : x * y < 16 ^ n := by
  apply (Nat.mul_lt_mul_of_lt_of_lt hx hy).trans_le
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) h

/-- Only k congruent to 6 modulo 15 could continue the displayed path
while preserving the residue modulo 5. -/
lemma no_next16 (x : ℕ) (hx : x < 16 ^ 2918) (hr : x % 15 = 6)
    (cert :
    let ds := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ x => x)
      (fun _ f b D x =>
        let M := D / (b + 1)
        f (b * b) D ((x &&& M) + (x / b &&& M)))
    (List.range 2924).all (fun j =>
      let k := 15 * j + 6
      !(ds 12 16 (16 ^ (2 ^ 12) - 1) (x * k) == k)) = true)
    (k : ℕ) (hk : 2 ≤ k) (hm : k % 5 = 1) (hd : digitSum 16 (x * k) = k) : False := by
  have hc := digit_mod (by decide : 3 ≤ 16) (x * k)
  rw [hd] at hc
  change x * k % 15 = k % 15 at hc
  rw [Nat.mul_mod, hr] at hc
  have hres : 15 * (k / 15) + 6 = k := by omega
  have hu := (wide_multiplier (by decide) (by decide) hx (by omega) hd).trans
    (show (16 - 1) * (2918 + Nat.log 16 2918 + 3) ≤ 43845 by decide)
  have hsize : x * k < 16 ^ (2 ^ 12) := by
    have hk' : k < 16 ^ 4 := by omega
    exact product_width16 hx hk' (by decide)
  have ht := List.all_eq_true.mp cert (k / 15) (List.mem_range.mpr (by omega))
  have hds := reduce_pairs (by decide : 1 < 16) (by decide : 16 = 2 ^ 4) (x * k) 12 hsize
  simp only [hres, hds, hd, beq_self_eq_true, Bool.not_true] at ht
  exact Bool.false_ne_true ht

-- The sequence of multipliers below is from @PythonProgrammer77, p16.path.
-- https://github.com/PythonProgrammer77/open-math-agents/blob/23756ba05bdfe5136a9f99e26f123fefb549c955/supplements/2026-12-28/harshad/p16.path
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem last_branch16 :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ (∀ i < 926, 2 ≤ digitSum 16 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 16 (a (i + 1))) ∧
      (∀ i < 926, digitSum 16 (a (i + 1)) % 5 = 1) ∧
      (∀ k : ℕ, 2 ≤ k → k % 5 = 1 → digitSum 16 (a 926 * k) ≠ k) ∧
      digitSum 16 (a 926 * 19989) = 19989 := by
  let x : ℕ :=
    0x1d04891357f565a28ffc05224d3594e1c71d613d7a84b217aa0c84f6b55489c8cf782fc527e9df3b31f1826837e7ffa914849eb8d5bcce1422009944a2330c022361c549878cab13618336c94a5257978644b7dfce95826dccbbdd4d999e0754afbd757945a513fb962543455c69ad1019a5b540df0f6c540068c624759e0a17f0cf2385cc46a214761d73ced7985a903bcc96b52911577651cdce452836ad2a9d102694e17220a53b3560cb500ff6c5c42b720a026ad9d1f8257650a528b03e7e67a53a205734336bb9beffed4d7189a7af542b434fc2865e91cc95b20b6da5de5c08898a1bcb23f1f3c32ee2498185b182823259bf8a4f6c46ec2a2394d8931d33310a6692c607efe81782525571b5adfc4aa6ba0596e9350a0fbe2cd36e4a9a93dd12560d9af49e92ce123a67190e03be6995678917eb6d34be6ad229db40569124ba9f9b5f3b6a694af207799a583ac8147f517c632c6db40b7cf2c42f66199a275cdabe817c2b12582e750d204704394790ae564ebb38466f9fdc90b9bfe4715c4310d8935b45d1f9f48669b81b5cba27df17dd7ae73cab01fc88be99e9d67a3dca373a665ef420d277009f58134aabf1867234e8631a35aa98768adc2b9b957e1efbe1926e7292ad0a458ec7c6a8292c3456e67266d4c891a64511e9283c0d04b3a8683e7ba13aa55e116c317b254ba8d79cbcbd7a8ddb6f7fe0ccc8de52d20e104b1733d072e5ff6ae309abf6c2ea46c5e89f019839a35dc298236a6ba622970251cac99788ab4deb439d5bb7204e394571ea4b4bfe832c2e9087929f29452144794c1cc42a3753b2a9b91ca18e6b4bd1be57f421fafc7b6ff5777841e6adc4c03d5ecc7c9ab748e63da32ecacdb732f57fe0eae1d149a603b9b424c11e0129f10b9a5a6f66c91ca2f54495039cb064088844b8b9f1f240b6eb3cfae6fb3be6d544b33bc8a82aa01edba1911ad1f70681c3cdf9cb464be5b87119335dda6bdee9375cd5dbdeecb066e8d918164ad1695f7747017481178ad1bcd62e5534b9d7e6efe0e3c0d6d2c53cdb2fe32e9195bac540c9b12aece5cff38773e5b242299cacabb9ac2d8e62fce84e560eeb0e3f55b31ac059289fbb3ee43e600384be4241d7f4db55a4ba01faff58d1324a68ec477a51257b79ccf98b3394913c995ab64c0e2e248075132280728ad6e0f86ee24ccaff13864e1dcd9e76f5e7f1fe65c908209ac951406370ee42f015c22512b503d9a6162cb799e675eb2d93fd5ad752ab4a45d88200468c6110c1e744fea701c1669abdd4377c4acb0120da782ce48339edc0a3eb3e77fe71aad663a66db8c59e6a104131d29d98fa89b0db256df81e643fa000e25405d34f6b7f9e73ee7076c334aa273949dd14b4bf9681e330d4b5fd08f7a7be602512db5e5b478cc36baa3b98540b50151bd50b42734f5d1af8d6fba76e0bbc401981a29c607b71b8e131123842c49e63bd6f528131bf9226dbc7bbde80c55d4b21e6f383a43ef7d59382d8b5a67ebcc585c6b55623aafe1ba3180860b7d834004ba881ab2fec2cac2749cdf4f4c5c5110c28c30bb5068242f53e9b499c6fd5dec5476b16ae97806d3fcd901939be05763702a914d59a74b814d3f847bf081ff813bf73afcfd6bf9e242ae2eed8b97bde6b1764cb0848833268eaf737a07ee4c452e2fafedac301c3cb35035b34284e3c22c9c2e3167a886112a6aa45e0d642bb275d4fcfa3e4576103c3fb309daea7b7a7daa1f5d48a99f7660c6e985425f18ce5b1ad29ca98083c814cbaaf79dc0f5d1cf5ec24d2340824586463158752973f33cd4c827cf6f799aa501fe88de05d97951333d8b6f83c3f5be22e3a058bd63c242962fe7b05c2903e19e5bcfbd80dca1ee18edc05a536ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  obtain ⟨a, h0, h, hm, he⟩ := path_cert 12 926 1
    0x04e8a04f5c04e9904da904e4e04d7c04db804d8b04cc804d4f04fa704e7b04d6d04d4f04d0404d2204d6d04dc704cf504dd604d7c04aca04bd804caa04b5104c4104c5f04c0504c6e04ae804a9d04bc904d1304caa04d3104be704b7e048f904b9c04a3404bd8049530496204b9c049cb04c9b04a8e0499e04a07048db04a160496204a43049f804a61049710483604a520483604827047fa04908049bc04971049080480904845047be04737047be0483604953046dd047a0049620480904656046560458404647047eb046ce04593046470451b04593045930458404629044df0454804683045cf046a1045570470a04368045390441c0463804494044c1045b1044670442b0445804476043590432c043d10443a0441c0440d043c20443a0420f0430e0426904485043680431d04377043d1042ff043950431d0430e0406b040e3041f10413d041e204287042d20425a04011042a50428703fe4040d4040d40405c041e203f7b04110041a6040d403fa803fb70404d0401103f3f041790405c03fe403e7c0416a03f7b03f2103e0403ff30400203ed603e4f03f5d03fe403f3f03eb803d6e03e0403dd703d1403ed603e0403df503dd703ce703e0403d4103db903d7d03d1403be803d0503c8d03c4203ae903bf703cba03bd903c5103c6003c7e03b3403ce703be803b7f03c0603a8f03be803ada03c0603c4203b7003be803b3403b4303a2603a3503af8039db039ea03bac03a7103981039f9039bd03b5203ada038cd03a8f03b160399f038cd0397203b16038be03945037380390903972037fb03954037bf03873036fc03765038910377403765036fc03756039090370b0387303675038460362a035ee03765036a20360c03558038cd03783035ee034fe035a3035d0034ef035940360c035fd035d0035df03576033ff034e0034b303558034590349503684033780343b03495033a5033960353a034b3033a5031b60326a033e10332d033780335a032c40322e0330f0322e032b50343b033e1032880322e0321f0313e032970314d0313e03210031b6031b602ff4031a7030c60316b03099030e4030f30322e02f9a02fe5030b70317a030c602f8b02e8c02fc702f400300302f9a02f7c02f400300302fd602f4f02f0402fa902f9a02d5102e8c02f9a02e0502f0402ed70303f02e2302f4002e0502dab02d4202e2302d8d02f8b02d0602d6f02df602d6002e4102cf702d6002d4202c6102ce802d6002dab02c6102dba02c2502ce802d2402cac02c9d02c7f02acc02c0702c0702be902a5402b0802b0802c0702b7102b8002b08029dc02a3602aea02af902b26029cd02a2702a4502abd02a7202a54028ec02a09029dc029cd029dc02a9f029a0029280290a02a9f029fa02964028830280b02829028650289202928029dc0280b0280b0280b027a2027cf02766028ec027c00281a0274802784027930261c02757026df0270c026df025b30263a026580263a027a20253b026b2024c302676025fe026c10254a0260d02568025950251d025ef025770260d0254a0256802379024c30231f02496024e10250e02478023f1023f1023e2024000250e024d2024b4023e2022e3023e202478023c402289022c502289023880238802310021e4022a702289022f20226b021d5022890218a021d5022e3022200224d0214e021210214e0209a02199020f402112021b70215d01fe6020d6020a9020e5020f40207c021b70204f0204f01ee70202201fd702022021120200401f8c01e6001f7d01f7d01f9b01f4101fb901f4101f0501e6f01e9c01ee701e9c01d7f01dca01e2401e6001e7e01c7101ed801df701d3401e8d01c7101d6101d5201d5201dac01d8e01c4401d8e01c6201d7f01cf801c6201bdb01d1601c6201c5301bf901ccb01c3501b2701c4401b4501bea01b3601adc01afa01bbd01aeb01a8201afa01a2801a8201b7201aeb01b1801afa01acd01a28019fb01a0a01a3701938019ec01a550197401992019b001a1901938018ed018cf018b1018b1018660180c017ee01857018b10182a01884017fd01884018ed0185701749018750186601839017760172b017c101758016e0017670163b016b3017c101749016e001677016a401659016e0016d1016860170d015960160e01596015e1015d20151e016860155a015870155a015a501596015c3014f1014f10154b014c401488014a60150f01488014f1014790146a014b501488014b5013020143d0135c013a7013a70135c012f3012c6013a70135c012990128a0135c011f40126c011a9012300123f0128a012e4011d6012300125d0124e0115e01221012120121201140010e601131010d701113010b9011130114001104010f5010b90105f01032012030108c0109b0108c010b900f60010050107d00fc900ff600fc900fc900f9c0105f00f8d00f6000f3300ef700f8d00f5100f0600f1500dad00ebb00ed900dcb00e0700eac00e5200e0700dcb00e0700e4300de900e0700d8000d9e00cae00d2600cf900ccc00c5400c9f00c6300ccc00d2600cf900c3600c8100c9000c5400c3600c8100c4500c5400c9f00b9100c3600bfa00beb00c0900b2800bcd00b8200b1900b3700b6400b3700b0a00b1900ace00b2800b3700add00afb00a8300a47009cf00b64009cf0099300a29009ed00a38009750093900a1a009660097500a3800948008ee008ee0095700957008df008a30092a008a3008ee008670091b00858008850080d0083a0074a007fe0081c007d1007a40072c007a40085800795007a400786007d10073b0078600768006ff0064b0071d0074a006c30066900678006c3006870065a005e2006a50067800600005a6006780061e005b50060000600005c4005f1005b5005d300579005f10051f00579005e2005010044d004d4004d4004d4004f2004a7004890046b00498004c500402004110045c0045c003f3004200045c003e4004020037b0038a003a8003c6003c6003030038a003990036c0034e0030300312002d6002f40034e003120029a0029a0029a0029a0028b0027c0029a0027c0025e0024000213002400024000231001f500213001d700222001d7001b9001500019b0016e001b900150001410018c0017d0013200132001140010500105000e700105000e7000e70009c000ba0008d000ab000ab0008d0006f0007e0007e0005100042000330002400024000240002400015000150000600006
    5 x (by decide +kernel)
  refine ⟨a, h0, h, hm, ?_⟩
  have hx : a 926 = x := he.resolve_left (by decide +kernel)
  rw [hx]
  constructor
  · exact no_next16 x (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact (reduce_pairs (by decide : 1 < 16) (by decide : 16 = 2 ^ 4)
      (x * 19989) 12 (by decide +kernel)).symm.trans (by decide +kernel)

lemma norm_step {b : ℕ} (hb : 7 ≤ b) {a : ℕ → ℕ} (i : ℕ)
    (h : 2 ≤ digitSum b (a (i + 1)) ∧ a (i + 1) = a i * digitSum b (a (i + 1))) :
    let k := digitSum b (a (i + 1))
    let x := (a i).divMaxPow b
    let L := Nat.log b x + 1
    1 < k ∧ k ≤ (b - 1) * (L + Nat.log b L + 3) ∧ digitSum b (x * k) = k ∧
      (x * k).divMaxPow b = (a (i + 1)).divMaxPow b := by
  let k := digitSum b (a (i + 1))
  let x := (a i).divMaxPow b
  have ht : 1 < k := h.1
  have he : a i * k = a (i + 1) := h.2.symm
  obtain ⟨hd, hh⟩ := strip_mul (by omega : 1 < b) (a i) k
  rw [he] at hd hh
  exact ⟨ht, wide_multiplier hb (Nat.succ_pos _) (Nat.lt_pow_succ_log_self
    (by omega : 1 < b) x) (by omega : 0 < k) hd, hd, hh⟩

/-- Traverse the prefix. P can be used to test a residue-restricted subtree. -/
lemma prefix_mem {b : ℕ} (hb : 7 ≤ b) {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1)))
    (h0 : a 0 = 1) (P : ℕ → Prop) [DecidablePred P] (n : ℕ) (hn : n ≤ N)
    (hf : ∀ i < n, P (digitSum b (a (i + 1)))) :
    let next := fun S : Finset ℕ => S.biUnion fun x =>
      let L := Nat.log b x + 1
      let U := L + Nat.log b L + 3
      ((range ((b - 1) * U + 1)).filter fun k =>
        P k ∧ x * k % (b - 1) = k % (b - 1) ∧
        digitSum b (x * k) = k).image fun k => (x * k).divMaxPow b
    (a n).divMaxPow b ∈ next^[n] {1} := by
  let next := fun S : Finset ℕ => S.biUnion fun x =>
      let L := Nat.log b x + 1
      let U := L + Nat.log b L + 3
      ((range ((b - 1) * U + 1)).filter fun k =>
        P k ∧ x * k % (b - 1) = k % (b - 1) ∧
        digitSum b (x * k) = k).image fun k => (x * k).divMaxPow b
  change (a n).divMaxPow b ∈ next^[n] {1}
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨_, hu, hd, he⟩ := norm_step hb (a := a) n (h n hn)
    have hm := digit_mod (by omega : 3 ≤ b) ((a n).divMaxPow b * digitSum b (a (n + 1)))
    rw [hd] at hm
    exact mem_biUnion.mpr ⟨_, ih (by omega) (fun i hi => hf i (by omega)),
      mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu),
        hf n (by omega), hm, hd⟩, he⟩⟩

/-- Once the whole factor b−1 is mandatory, try only possible borrow counts.
The test at each state uses at most L + log_b L + 3 positive candidates. -/
lemma tail_mem {b : ℕ} (hb : 7 ≤ b) {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1)))
    (t : ℕ) (hf : ∀ i ≥ t, i < N → b - 1 ∣ digitSum b (a (i + 1)))
    {start : Finset ℕ} (hs : (a t).divMaxPow b ∈ start) (n : ℕ) (hn : t + n ≤ N) :
    let next := fun S : Finset ℕ => S.biUnion fun x =>
      let L := Nat.log b x + 1
      let U := L + Nat.log b L + 3
      ((range (U + 1)).filter fun c =>
        let z := x * c
        0 < c ∧ ((range (Nat.log b ((b - 1) * z) + 1)).filter fun i =>
          (b * z) % b ^ (i + 1) < z % b ^ (i + 1)).card = c).image
            fun c => ((b - 1) * (x * c)).divMaxPow b
    (a (t + n)).divMaxPow b ∈ next^[n] start := by
  let next := fun S : Finset ℕ => S.biUnion fun x =>
      let L := Nat.log b x + 1
      let U := L + Nat.log b L + 3
      ((range (U + 1)).filter fun c =>
        let z := x * c
        0 < c ∧ ((range (Nat.log b ((b - 1) * z) + 1)).filter fun i =>
          (b * z) % b ^ (i + 1) < z % b ^ (i + 1)).card = c).image
            fun c => ((b - 1) * (x * c)).divMaxPow b
  change (a (t + n)).divMaxPow b ∈ next^[n] start
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨ht, hu, hd, he⟩ := norm_step hb (a := a) (t + n)
      (h (t + n) (by omega))
    obtain ⟨c, hc⟩ := hf (t + n) (by omega) (by omega)
    rw [hc] at ht hu hd he
    have hp : 0 < c := Nat.pos_of_ne_zero fun e => by simp [e] at ht
    have hu' := Nat.le_of_mul_le_mul_left hu (by omega : 0 < b - 1)
    rw [mul_left_comm _ (b - 1)] at hd he
    rw [carry_count b _ (by omega)] at hd
    have heq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b - 1) hd
    exact mem_biUnion.mpr ⟨_, ih (by omega), mem_image.mpr ⟨c,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu'), hp, heq⟩, he⟩⟩

/-- Appending the reduced search to the ordinary prefix suffices. -/
lemma excludes {b t n : ℕ} (hb : 7 ≤ b) {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1)))
    (h0 : a 0 = 1) (hf : ∀ i ≥ t, i < N → b - 1 ∣ digitSum b (a (i + 1)))
    (empty :
    let pre := fun S : Finset ℕ => S.biUnion fun x =>
      let L := Nat.log b x + 1
      let U := L + Nat.log b L + 3
      ((range ((b - 1) * U + 1)).filter fun k =>
        1 < k ∧ x * k % (b - 1) = k % (b - 1) ∧
        digitSum b (x * k) = k).image fun k => (x * k).divMaxPow b
    let tail := fun S : Finset ℕ => S.biUnion fun x =>
      let L := Nat.log b x + 1
      let U := L + Nat.log b L + 3
      ((range (U + 1)).filter fun c =>
        let z := x * c
        0 < c ∧ ((range (Nat.log b ((b - 1) * z) + 1)).filter fun i =>
          (b * z) % b ^ (i + 1) < z % b ^ (i + 1)).card = c).image
            fun c => ((b - 1) * (x * c)).divMaxPow b
    tail^[n] (pre^[t] {1}) = ∅) : N < t + n := by
  by_contra! hlt
  have hp := prefix_mem hb h h0 (fun k => 1 < k) t (by omega)
    (fun i _ => (h i (by omega)).1)
  have hq := tail_mem hb h t hf hp n hlt
  exact Finset.ne_empty_of_mem hq empty

/-- At most one normalized state after the 926th step with residue 1 mod 5.
A witness and the absence of an allowed continuation are proved above. -/
def H1 : Prop :=
  let b := 16
  let next := fun S : Finset ℕ => S.biUnion fun x =>
    let L := Nat.log b x + 1
    let U := L + Nat.log b L + 3
    ((range ((b - 1) * U + 1)).filter fun k =>
      (1 < k ∧ k % 5 = 1) ∧ x * k % (b - 1) = k % (b - 1) ∧
      digitSum b (x * k) = k).image fun k => (x * k).divMaxPow b
  (next^[926] {1}).card ≤ 1

lemma restricted_mem {b p n : ℕ} (hb : 7 ≤ b) (hp : p ∣ b - 1) (hp' : 1 < p)
    {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1)))
    (h0 : a 0 = 1) (hn : n ≤ N)
    (hlast : a n ≡ 1 [MOD p]) :
    let next := fun S : Finset ℕ => S.biUnion fun x =>
      let L := Nat.log b x + 1
      let U := L + Nat.log b L + 3
      ((range ((b - 1) * U + 1)).filter fun k =>
        (1 < k ∧ k % p = 1) ∧ x * k % (b - 1) = k % (b - 1) ∧
        digitSum b (x * k) = k).image fun k => (x * k).divMaxPow b
    (a n).divMaxPow b ∈ next^[n] {1} := by
  apply prefix_mem hb h h0 (fun k => 1 < k ∧ k % p = 1) n hn
  intro i hi
  have hr := earlier_one (by omega) hp h (by omega : i + 1 ≤ n) hn hlast
  have hd := (digit_mod (by omega : 3 ≤ b) (a (i + 1))).of_dvd hp
  exact ⟨(h i (by omega)).1, (show digitSum b (a (i + 1)) % p = 1 % p from
    hd.symm.trans hr).trans (Nat.mod_eq_of_lt hp')⟩

lemma same_terminal {n N : ℕ} {a c : ℕ → ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 16 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 16 (a (i + 1)))
    (h0 : a 0 = 1) (hn : n ≤ N) (hl : a n ≡ 1 [MOD 5])
    (hc : ∀ i < n, 2 ≤ digitSum 16 (c (i + 1)) ∧
      c (i + 1) = c i * digitSum 16 (c (i + 1)))
    (hc0 : c 0 = 1) (hcm : ∀ i < n, digitSum 16 (c (i + 1)) % 5 = 1)
    (hsmall :
    let b := 16
    let next := fun S : Finset ℕ => S.biUnion fun x =>
      let L := Nat.log b x + 1
      let U := L + Nat.log b L + 3
      ((range ((b - 1) * U + 1)).filter fun k =>
        (1 < k ∧ k % 5 = 1) ∧ x * k % (b - 1) = k % (b - 1) ∧
        digitSum b (x * k) = k).image fun k => (x * k).divMaxPow b
    (next^[n] {1}).card ≤ 1) :
    (a n).divMaxPow 16 = (c n).divMaxPow 16 := by
  have ha := restricted_mem (by decide) (by decide) (by decide) h h0 hn hl
  have hc' := prefix_mem (by decide : 7 ≤ 16) (a := c) (N := n) hc hc0
    (fun k => 1 < k ∧ k % 5 = 1) n le_rfl (fun i hi => ⟨(hc i hi).1, hcm i hi⟩)
  exact Finset.card_le_one_iff.mp hsmall ha hc'

lemma exit_16_5 (h1 : H1) {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 16 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 16 (a (i + 1)))
    (h0 : a 0 = 1) (hn : 927 ≤ N) : ¬ a 927 ≡ 1 [MOD 5] := by
  intro hlast
  have hl := earlier_one (by decide) (by decide) h (by decide : 926 ≤ 927) hn hlast
  obtain ⟨c, hc0, hc, hcm, hce, _⟩ := last_branch16
  have he := same_terminal (a := a) (c := c) h h0 (by omega) hl hc hc0 hcm h1
  let k := digitSum 16 (a 927)
  have hmul : a 926 * k = a 927 := (h 926 hn).2.symm
  have hd := (digit_mod (by decide : 3 ≤ 16) (a 927)).of_dvd (show 5 ∣ 16 - 1 by decide)
  apply hce k (h 926 hn).1 (hd.symm.trans hlast)
  have hsame := (unique_depth (by decide : 1 < 16) h h0 hc hc0 (by omega : 926 ≤ N)
    (by decide : 926 ≤ 926) he).2 926 le_rfl
  rw [← hsame, hmul]

/-- Even a composite base is coprime to b−1. Stripping whole base
powers cannot hide any of the factors accumulated since time t. -/
lemma accumulating {b : ℕ} (hb : 1 < b) {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1)))
    (t : ℕ) (hf : ∀ i ≥ t, i < N → b - 1 ∣ digitSum b (a (i + 1))) (n : ℕ)
    (hn : t + n ≤ N) :
    (b - 1) ^ n ∣ (a (t + n)).divMaxPow b := by
  have hu : (b - 1) ^ n ∣ a (t + n) := by
    induction n with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, (h (t + i) (by omega)).2, pow_succ]
      exact Nat.mul_dvd_mul (ih (by omega)) (hf _ (by omega) (by omega))
  have hc : (b - 1).Coprime b :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ b)).mpr (by simp)
  apply ((hc.pow_left n).pow_right (padicValNat b (a (t + n)))).dvd_of_dvd_mul_left
  rw [Nat.pow_padicValNat_mul_divMaxPow]
  exact hu

/-- It suffices to exhibit an invariant set avoiding a single fixed power.
The set can be infinite, so this does not require an explicit height. -/
lemma invariant_height {b t : ℕ} (hb : 7 ≤ b)
    (hf : ∀ {a : ℕ → ℕ} {N : ℕ}
      (_h : ∀ i < N, 2 ≤ digitSum b (a (i + 1)) ∧
        a (i + 1) = a i * digitSum b (a (i + 1))) (_h0 : a 0 = 1)
      (i : ℕ), t ≤ i → i < N → b - 1 ∣ digitSum b (a (i + 1)))
    (trap :
    let pre := fun S : Finset ℕ => S.biUnion fun x =>
      let L := Nat.log b x + 1
      let U := L + Nat.log b L + 3
      ((range ((b - 1) * U + 1)).filter fun k =>
        1 < k ∧ x * k % (b - 1) = k % (b - 1) ∧
        digitSum b (x * k) = k).image fun k => (x * k).divMaxPow b
    let tail := fun S : Finset ℕ => S.biUnion fun x =>
      let L := Nat.log b x + 1
      let U := L + Nat.log b L + 3
      ((range (U + 1)).filter fun c =>
        let z := x * c
        0 < c ∧ ((range (Nat.log b ((b - 1) * z) + 1)).filter fun i =>
          (b * z) % b ^ (i + 1) < z % b ^ (i + 1)).card = c).image
            fun c => ((b - 1) * (x * c)).divMaxPow b
    ∃ (e : ℕ) (A : Set ℕ), (∀ x ∈ pre^[t] {1}, x ∈ A) ∧
      ∀ x ∈ A, (¬ (b - 1) ^ e ∣ x) ∧ ∀ y ∈ tail {x}, y ∈ A) :
    ∃ M : ℕ, ∀ {a : ℕ → ℕ} {N : ℕ},
      (∀ i < N, 2 ≤ digitSum b (a (i + 1)) ∧ a (i + 1) = a i * digitSum b (a (i + 1))) →
      a 0 = 1 → N < M := by
  obtain ⟨e, A, hstart, hclosed⟩ := trap
  refine ⟨t + e, ?_⟩
  intro a N h h0
  by_contra! hlength
  have hd := @hf a N h h0
  have hold (n : ℕ) (hn : t + n ≤ N) : (a (t + n)).divMaxPow b ∈ A := by
    induction n with
    | zero =>
      exact hstart _ (prefix_mem hb h h0 (fun k => 1 < k) t hn (fun i _ => (h i (by omega)).1))
    | succ n ih =>
      apply (hclosed _ (ih (by omega))).2
      exact tail_mem hb h (t + n) (fun i hi => hd i (by omega))
        (mem_singleton_self _) 1 hn
  exact (hclosed _ (hold e hlength)).1 (accumulating (by omega) h t hd e hlength)

/-- Fixed level tests. Here d counts edges from the root and t counts
ordinary steps before changing to the borrow-count transition. -/
def H2 : Prop :=
  ∀ b t d : ℕ, ((b = 7 ∧ t = 30 ∧ d = 2047) ∨
    (b = 13 ∧ t = 25 ∧ d = 3434) ∨
    (b = 15 ∧ t = 28 ∧ d = 2409) ∨
    (b = 17 ∧ t = 2 ∧ d = 1474)) →
    let pre := fun S : Finset ℕ => S.biUnion fun x =>
      let L := Nat.log b x + 1
      let U := L + Nat.log b L + 3
      ((range ((b - 1) * U + 1)).filter fun k =>
        1 < k ∧ x * k % (b - 1) = k % (b - 1) ∧
        digitSum b (x * k) = k).image fun k => (x * k).divMaxPow b
    let tail := fun S : Finset ℕ => S.biUnion fun x =>
      let L := Nat.log b x + 1
      let U := L + Nat.log b L + 3
      ((range (U + 1)).filter fun c =>
        let z := x * c
        0 < c ∧ ((range (Nat.log b ((b - 1) * z) + 1)).filter fun i =>
          (b * z) % b ^ (i + 1) < z % b ^ (i + 1)).card = c).image
            fun c => ((b - 1) * (x * c)).divMaxPow b
    tail^[d - t] (pre^[t] {1}) = ∅

/-- For base 11 use a closed set of normalized states. One power is to be
excluded uniformly, with no bound on the states. -/
def H3 : Prop :=
  let b := 11
  let t := 11
  let pre := fun S : Finset ℕ => S.biUnion fun x =>
    let L := Nat.log b x + 1
    let U := L + Nat.log b L + 3
    ((range ((b - 1) * U + 1)).filter fun k =>
      1 < k ∧ x * k % (b - 1) = k % (b - 1) ∧
      digitSum b (x * k) = k).image fun k => (x * k).divMaxPow b
  let tail := fun S : Finset ℕ => S.biUnion fun x =>
    let L := Nat.log b x + 1
    let U := L + Nat.log b L + 3
    ((range (U + 1)).filter fun c =>
      let z := x * c
      0 < c ∧ ((range (Nat.log b ((b - 1) * z) + 1)).filter fun i =>
        (b * z) % b ^ (i + 1) < z % b ^ (i + 1)).card = c).image
          fun c => ((b - 1) * (x * c)).divMaxPow b
  ∃ (e : ℕ) (A : Set ℕ), (∀ x ∈ pre^[t] {1}, x ∈ A) ∧
    ∀ x ∈ A, (¬ (b - 1) ^ e ∣ x) ∧ ∀ y ∈ tail {x}, y ∈ A

/-- The corresponding invariant in the even base, after the longer prefix. -/
def H4 : Prop :=
  let b := 16
  let t := 927
  let pre := fun S : Finset ℕ => S.biUnion fun x =>
    let L := Nat.log b x + 1
    let U := L + Nat.log b L + 3
    ((range ((b - 1) * U + 1)).filter fun k =>
      1 < k ∧ x * k % (b - 1) = k % (b - 1) ∧
      digitSum b (x * k) = k).image fun k => (x * k).divMaxPow b
  let tail := fun S : Finset ℕ => S.biUnion fun x =>
    let L := Nat.log b x + 1
    let U := L + Nat.log b L + 3
    ((range (U + 1)).filter fun c =>
      let z := x * c
      0 < c ∧ ((range (Nat.log b ((b - 1) * z) + 1)).filter fun i =>
        (b * z) % b ^ (i + 1) < z % b ^ (i + 1)).card = c).image
          fun c => ((b - 1) * (x * c)).divMaxPow b
  ∃ (e : ℕ) (A : Set ℕ), (∀ x ∈ pre^[t] {1}, x ∈ A) ∧
    ∀ x ∈ A, (¬ (b - 1) ^ e ∣ x) ∧ ∀ y ∈ tail {x}, y ∈ A

/-- For a single factor 2 we gain one step. Already the incoming
multiplier at a position failing the oddness test is even. -/
lemma even_entry {b : ℕ} (hb : 3 ≤ b) (hp : 2 ∣ b - 1)
    {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1)))
    {d : ℕ} (hd : ¬ a d ≡ 1 [MOD 2]) {j : ℕ} (hj : d ≤ j) (hjN : j ≤ N) :
    2 ∣ digitSum b (a j) := by
  have he : ¬ a j ≡ 1 [MOD 2] := fun h1 => hd (earlier_one hb hp h hj hjN h1)
  apply ((digit_mod hb (a j)).dvd_iff hp).mp
  change a j % 2 ≠ 1 at he
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem forced_7 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 7 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 7 (a (i + 1)))
    (h0 : a 0 = 1) (i : ℕ) (hi : 30 ≤ i) (hiN : i < N) :
    6 ∣ digitSum 7 (a (i + 1)) := by
  apply (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
  · exact even_entry (by decide) (by decide) h (exit_7_2 h h0 (by omega))
      (by omega) hiN
  · exact force_power (e := 1) (p := 3) (by decide) (by decide) (by decide)
      (by decide) h h0 (exit_7_3 h h0 (by omega)) (by omega : 5 ≤ i) hiN

theorem forced_11 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 11 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 11 (a (i + 1)))
    (h0 : a 0 = 1) (i : ℕ) (hi : 11 ≤ i) (hiN : i < N) :
    10 ∣ digitSum 11 (a (i + 1)) := by
  apply (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd
  · exact even_entry (by decide) (by decide) h (exit_11_2 h h0 (by omega))
      (by omega) hiN
  · exact force_power (e := 1) (p := 5) (by decide) (by decide) (by decide)
      (by decide) h h0 (exit_11_5 h h0 (by omega)) (by omega : 10 ≤ i) hiN

theorem forced_13 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 13 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 13 (a (i + 1)))
    (h0 : a 0 = 1) (i : ℕ) (hi : 25 ≤ i) (hiN : i < N) :
    12 ∣ digitSum 13 (a (i + 1)) := by
  apply (show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd
  · exact force_power (e := 2) (p := 2) (by decide) (by decide) (by decide)
      (by decide) h h0 (exit_13_2 h h0 (by omega)) (by omega : 25 ≤ i) hiN
  · exact force_power (e := 1) (p := 3) (by decide) (by decide) (by decide)
      (by decide) h h0 (exit_13_3 h h0 (by omega)) (by omega : 11 ≤ i) hiN

theorem forced_15 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 15 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 15 (a (i + 1)))
    (h0 : a 0 = 1) (i : ℕ) (hi : 28 ≤ i) (hiN : i < N) :
    14 ∣ digitSum 15 (a (i + 1)) := by
  apply (show Nat.Coprime 2 7 by decide).mul_dvd_of_dvd_of_dvd
  · exact even_entry (by decide) (by decide) h (exit_15_2 h h0 (by omega))
      (by omega) hiN
  · exact force_power (e := 1) (p := 7) (by decide) (by decide) (by decide)
      (by decide) h h0 (exit_15_7 h h0 (by omega)) (by omega : 10 ≤ i) hiN

/-- This part of the even-base filter needs no hypothesis H1. -/
theorem forced_16_3 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 16 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 16 (a (i + 1)))
    (h0 : a 0 = 1) (i : ℕ) (hi : 10 ≤ i) (hiN : i < N) :
    3 ∣ digitSum 16 (a (i + 1)) := by
  exact force_power (e := 1) (p := 3) (by decide) (by decide) (by decide)
    (by decide) h h0 (exit_16_3 h h0 (by omega)) hi hiN

theorem forced_16 (h1 : H1) {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 16 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 16 (a (i + 1)))
    (h0 : a 0 = 1) (i : ℕ) (hi : 927 ≤ i) (hiN : i < N) :
    15 ∣ digitSum 16 (a (i + 1)) := by
  apply (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd
  · exact forced_16_3 h h0 i (by omega) hiN
  · exact force_power (e := 1) (p := 5) (by decide) (by decide) (by decide)
      (by decide) h h0 (exit_16_5 h1 h h0 (by omega)) (by omega : 927 ≤ i) hiN

theorem forced_17 {a : ℕ → ℕ} {N : ℕ}
    (h : ∀ i < N, 2 ≤ digitSum 17 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 17 (a (i + 1)))
    (h0 : a 0 = 1) (i : ℕ) (hi : 2 ≤ i) (hiN : i < N) :
    16 ∣ digitSum 17 (a (i + 1)) := by
  exact force_power (e := 4) (p := 2) (by decide) (by decide) (by decide)
    (by decide) h h0 (exit_17_2 h h0 (by omega)) (by omega : 2 ≤ i) hiN

/-- A short witness for the last exception. Each k is verified as a
digit sum. Divisibility of the endpoint is read modulo m. -/
lemma witness {b m : ℕ} (hb : 3 ≤ b) (hm : m ∣ b - 1) (ks : List ℕ) (x : ℕ)
    (cert :
      let ds := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
        (fun _ f n => if n < b then n else n % b + f (n / b)) 72
      ks.foldr (fun k f y =>
        decide (2 ≤ k) && decide (y * k < b ^ 72) &&
          (ds (y * k) == k) && f (y * k)) (fun y => decide (¬ m ∣ y)) x = true) :
    ∃ a : ℕ → ℕ, a 0 = x ∧ (∀ i < ks.length, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1))) ∧ ¬ m ∣ digitSum b (a ks.length) := by
  let ds := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ f n => if n < b then n else n % b + f (n / b)) 72
  let test := fun k (f : ℕ → Bool) y =>
    decide (2 ≤ k) && decide (y * k < b ^ 72) && (ds (y * k) == k) && f (y * k)
  let stop := fun y : ℕ => decide (¬ m ∣ y)
  change ks.foldr test stop x = true at cert
  induction ks generalizing x with
  | nil =>
    change decide (¬ m ∣ x) = true at cert
    exact ⟨fun _ => x, rfl, fun i hi => by simp at hi,
      fun he => of_decide_eq_true cert (((digit_mod hb x).dvd_iff hm).mpr he)⟩
  | cons k ks ih =>
    rw [List.foldr_cons] at cert
    unfold test at cert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cert
    obtain ⟨⟨⟨hpos, hlt⟩, he⟩, ht⟩ := cert
    have hd : digitSum b (x * k) = k :=
      (eval_digits (by omega : 2 ≤ b) 72 _ hlt).symm.trans he
    obtain ⟨a, ha, h, hlast⟩ := ih _ ht
    refine ⟨fun i => Nat.casesOn (motive := fun _ => ℕ) i x a, rfl, ?_, hlast⟩
    intro i hi
    rw [List.length_cons] at hi
    cases i with
    | zero =>
      change 2 ≤ digitSum b (a 0) ∧ a 0 = x * digitSum b (a 0)
      rw [ha, hd]
      exact ⟨hpos, rfl⟩
    | succ i => exact h i (by omega)

lemma last_of {b m t : ℕ} (ht : 0 < t)
    (hw : ∃ a : ℕ → ℕ, a 0 = 1 ∧ (∀ i < t, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1))) ∧ ¬ m ∣ digitSum b (a t))
    (hf : ∀ {a : ℕ → ℕ} {N : ℕ}, (∀ i < N, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1))) → a 0 = 1 →
      ∀ i ≥ t, i < N → m ∣ digitSum b (a (i + 1))) :
    IsGreatest {n : ℕ | 0 < n ∧ ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ i < n, 2 ≤ digitSum b (a (i + 1)) ∧
        a (i + 1) = a i * digitSum b (a (i + 1))) ∧ ¬ m ∣ digitSum b (a n)} t := by
  refine ⟨⟨ht, hw⟩, ?_⟩
  rintro (_ | n) ⟨_, a, h0, h, he⟩
  · exact Nat.zero_le _
  by_contra! hlt
  exact he (hf h h0 n (by omega) (by omega))

/-- At the end of the path in the restricted base-16 class, the
multiplier 19989 leaves that class without being divisible by 15. -/
theorem exceptional_16 :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ (∀ i < 927, 2 ≤ digitSum 16 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 16 (a (i + 1))) ∧ ¬ 15 ∣ digitSum 16 (a 927) := by
  obtain ⟨a, h0, h, _, _, he⟩ := last_branch16
  let c := fun i : ℕ => if i ≤ 926 then a i else a 926 * 19989
  have hc (i : ℕ) (hi : i ≤ 926) : c i = a i := if_pos hi
  have hl : c 927 = a 926 * 19989 := if_neg (by decide)
  refine ⟨c, (hc 0 (by decide)).trans h0, ?_, ?_⟩
  · intro i hi
    rw [hc i (by omega)]
    by_cases ht : i < 926
    · rw [hc (i + 1) (by omega)]
      exact h i ht
    · rw [show i = 926 by omega, show 926 + 1 = 927 by decide, hl, he]
      exact ⟨by decide, rfl⟩
  · rw [hl, he]
    decide

set_option maxRecDepth 4000 in
theorem last_exception_7 :
    IsGreatest {n : ℕ | 0 < n ∧ ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ i < n, 2 ≤ digitSum 7 (a (i + 1)) ∧
        a (i + 1) = a i * digitSum 7 (a (i + 1))) ∧ ¬ 6 ∣ digitSum 7 (a n)} 30 := by
  exact last_of (by decide : 0 < 30)
    (witness (by decide : 3 ≤ 7) (by decide : 6 ∣ 7 - 1)
      [3, 3, 9, 9, 15, 27, 33, 27, 33, 39, 45, 69, 69, 63, 81,
        75, 69, 87, 99, 105, 117, 135, 147, 129, 141, 165, 117, 183, 165, 171] 1 (by decide +kernel))
    (fun {a N} => @forced_7 a N)

set_option maxRecDepth 4000 in
theorem last_exception_11 :
    IsGreatest {n : ℕ | 0 < n ∧ ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ i < n, 2 ≤ digitSum 11 (a (i + 1)) ∧
        a (i + 1) = a i * digitSum 11 (a (i + 1))) ∧ ¬ 10 ∣ digitSum 11 (a n)} 11 := by
  exact last_of (by decide : 0 < 11)
    (witness (by decide : 3 ≤ 11) (by decide : 10 ∣ 11 - 1)
      [7, 15, 25, 25, 35, 35, 55, 75, 75, 75, 65] 1 (by decide +kernel))
    (fun {a N} => @forced_11 a N)

set_option maxRecDepth 4000 in
theorem last_exception_13 :
    IsGreatest {n : ℕ | 0 < n ∧ ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ i < n, 2 ≤ digitSum 13 (a (i + 1)) ∧
        a (i + 1) = a i * digitSum 13 (a (i + 1))) ∧ ¬ 12 ∣ digitSum 13 (a n)} 25 := by
  exact last_of (by decide : 0 < 25)
    (witness (by decide : 3 ≤ 13) (by decide : 12 ∣ 13 - 1)
      [9, 9, 9, 33, 33, 45, 33, 33, 57, 93, 105, 117, 93, 81, 93,
        141, 153, 141, 153, 201, 189, 213, 237, 291, 282] 1 (by decide +kernel))
    (fun {a N} => @forced_13 a N)

set_option maxRecDepth 4000 in
theorem last_exception_15 :
    IsGreatest {n : ℕ | 0 < n ∧ ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ i < n, 2 ≤ digitSum 15 (a (i + 1)) ∧
        a (i + 1) = a i * digitSum 15 (a (i + 1))) ∧ ¬ 14 ∣ digitSum 15 (a n)} 28 := by
  exact last_of (by decide : 0 < 28)
    (witness (by decide : 3 ≤ 15) (by decide : 14 ∣ 15 - 1)
      [11, 7, 35, 21, 21, 35, 49, 49, 63, 63, 77, 91, 105, 133, 105,
        133, 147, 147, 147, 161, 189, 189, 259, 231, 273, 301, 301, 343] 1 (by decide +kernel))
    (fun {a N} => @forced_15 a N)

set_option maxRecDepth 4000 in
theorem last_exception_16_3 :
    IsGreatest {n : ℕ | 0 < n ∧ ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ i < n, 2 ≤ digitSum 16 (a (i + 1)) ∧
        a (i + 1) = a i * digitSum 16 (a (i + 1))) ∧ ¬ 3 ∣ digitSum 16 (a n)} 10 := by
  exact last_of (by decide : 0 < 10)
    (witness (by decide : 3 ≤ 16) (by decide : 3 ∣ 16 - 1)
      [4, 10, 25, 10, 25, 55, 40, 55, 70, 95] 1 (by decide +kernel))
    (fun {a N} => @forced_16_3 a N)

set_option maxRecDepth 4000 in
theorem last_exception_16 (h1 : H1) :
    IsGreatest {n : ℕ | 0 < n ∧ ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ i < n, 2 ≤ digitSum 16 (a (i + 1)) ∧
        a (i + 1) = a i * digitSum 16 (a (i + 1))) ∧ ¬ 15 ∣ digitSum 16 (a n)} 927 := by
  exact last_of (by decide : 0 < 927)
    exceptional_16
    (fun {a N} => @forced_16 h1 a N)

set_option maxRecDepth 4000 in
theorem last_exception_17 :
    IsGreatest {n : ℕ | 0 < n ∧ ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ i < n, 2 ≤ digitSum 17 (a (i + 1)) ∧
        a (i + 1) = a i * digitSum 17 (a (i + 1))) ∧ ¬ 16 ∣ digitSum 17 (a n)} 2 := by
  exact last_of (by decide : 0 < 2)
    (witness (by decide : 3 ≤ 17) (by decide : 16 ∣ 17 - 1)
      [3, 8] 1 (by decide +kernel))
    (fun {a N} => @forced_17 a N)

/-- Recover the quotient of one packed two-digit block by a
constant reciprocal. The strict upper error is less than 1/b. -/
lemma reciprocal {b R u : ℕ} (hb : 1 < b) (hR : b ^ 3 ≤ R) (hu : u < b * b) :
    u * (R / b + 1) / R = u / b := by
  have hp : 0 < b := by omega
  let C := R / b + 1
  have hc : R < C * b := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hc' : C * b ≤ R + b := by
    unfold C
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self R b) _
  have hu' : u * b < R := (Nat.mul_lt_mul_of_pos_right hu hp).trans_le (by
    simpa [pow_succ] using hR)
  have hq : u < (u / b + 1) * b :=
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  apply Nat.div_eq_of_lt_le
  · calc
      u / b * R ≤ u / b * (C * b) := Nat.mul_le_mul_left _ hc.le
      _ = u / b * b * C := by ring
      _ ≤ u * C := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  · apply Nat.lt_of_mul_lt_mul_right (a := b)
    calc
      u * C * b = u * (C * b) := by ring
      _ ≤ u * (R + b) := Nat.mul_le_mul_left u hc'
      _ = u * R + u * b := Nat.mul_add _ _ _
      _ < u * R + R := Nat.add_lt_add_left hu' _
      _ = (u + 1) * R := by ring
      _ ≤ (u / b + 1) * b * R := Nat.mul_le_mul_right R hq
      _ = (u / b + 1) * R * b := by ring

lemma eval_rec {R : ℕ} (hR : 1 < R) (b n : ℕ) :
    Nat.ofDigits b (Nat.digits R n) =
    n % R + b * Nat.ofDigits b (Nat.digits R (n / R)) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  rw [Nat.digits_def' hR h, Nat.ofDigits_cons]

lemma digit_bound_iff {R b n : ℕ} (hR : 1 < R) (hb : 0 < b) :
    (∀ d ∈ Nat.digits R n, d < b) ↔
      n % R < b ∧ ∀ d ∈ Nat.digits R (n / R), d < b := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h, hb]
  rw [Nat.digits_def' hR h]
  simp

lemma separate {R b w : ℕ} (hb : 1 < b) (hR : b ^ 3 ≤ R) (hw : R = 2 ^ w)
    (u v m : ℕ) (hu : u < b * b) :
    let C := R / b + 1
    let M := ((R * R) ^ m - 1) / (R + 1)
    let z := u + R * R * v
    let Q := (v * C / R &&& M)
    (z * C / R &&& (((R * R) ^ (m + 1) - 1) / (R + 1))) =
      u / b + R * R * Q := by
  have hbR : b * b ≤ R := by
    exact (show b * b ≤ b ^ 3 by
      rw [pow_succ, pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)).trans hR
  have hR1 : 1 < R := by nlinarith
  let C := R / b + 1
  have hc : C ≤ R := by
    exact (Nat.div_lt_self (by omega : 0 < R) hb)
  have huc : u * C < R * R := Nat.mul_lt_mul_of_lt_of_le (hu.trans_le hbR) hc
    (by omega)
  let z := u + R * R * v
  have hhi : z * C / (R * R) = v * C := by
    unfold z
    rw [Nat.add_mul, Nat.mul_assoc (R * R), Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt huc, zero_add]
  have hlow : z * C / R % R = u / b := by
    unfold z
    rw [Nat.add_mul, Nat.mul_assoc (R * R), Nat.mul_assoc R,
      Nat.add_mul_div_left _ _ (by omega : 0 < R), Nat.add_mul_mod_self_left]
    have hh := reciprocal hb hR hu
    rw [show u * C / R = u / b from hh, Nat.mod_eq_of_lt]
    exact (Nat.div_le_self u _).trans_lt (hu.trans_le hbR)
  have htop : z * C / R / (R * R) = v * C / R := by
    rw [Nat.div_div_eq_div_mul, mul_comm R (R * R), ← Nat.div_div_eq_div_mul, hhi]
  dsimp only
  rw [mask_rec hR1, mask_split hR1 hw, hlow, htop]

/-- Convert all two-digit blocks from radix b² to two digits in radix R.
The wider lanes leave space for the reciprocal product. -/
lemma unpack_step {R b w : ℕ} (hb : 1 < b) (hR : b ^ 3 ≤ R) (hw : R = 2 ^ w)
    (m n : ℕ) (hn : n < (R * R) ^ m) (hd : ∀ d ∈ Nat.digits (R * R) n, d < b * b) :
    let C := R / b + 1
    let M := ((R * R) ^ m - 1) / (R + 1)
    let y := n + (R - b) * (n * C / R &&& M)
    y < (R * R) ^ m ∧ (∀ d ∈ Nat.digits R y, d < b) ∧
      Nat.ofDigits b (Nat.digits R y) = Nat.ofDigits (b * b) (Nat.digits (R * R) n) := by
  have hbR : b ≤ R := (show b ≤ b ^ 3 from Nat.le_self_pow (by decide) _).trans hR
  have hp : 0 < b := by omega
  have hr : 1 < R := by omega
  have hr2 : 1 < R * R := by nlinarith
  induction m generalizing n with
  | zero =>
    rw [pow_zero] at hn
    simp [show n = 0 by omega]
  | succ m ih =>
    rw [pow_succ] at hn
    let u := n % (R * R)
    let v := n / (R * R)
    have hn' : u + R * R * v = n := Nat.mod_add_div _ _
    obtain ⟨hu, hv⟩ := (digit_bound_iff hr2 (by positivity : 0 < b * b)).mp hd
    have huv : u < b * b := hu
    have hvl : v < (R * R) ^ m := (Nat.div_lt_iff_lt_mul (by omega)).mpr hn
    let C := R / b + 1
    let M := ((R * R) ^ m - 1) / (R + 1)
    let z := v + (R - b) * (v * C / R &&& M)
    let y := n + (R - b) * (n * C / R &&& (((R * R) ^ (m + 1) - 1) / (R + 1)))
    obtain ⟨hz, hz', hval⟩ : z < (R * R) ^ m ∧ (∀ d ∈ Nat.digits R z, d < b) ∧
        Nat.ofDigits b (Nat.digits R z) = Nat.ofDigits (b * b) (Nat.digits (R * R) v) :=
      ih v hvl hv
    have hq : (n * C / R &&& (((R * R) ^ (m + 1) - 1) / (R + 1))) =
        u / b + R * R * (v * C / R &&& M) := by
      have hh := separate hb hR hw u v m huv
      dsimp only at hh
      rw [hn'] at hh
      exact hh
    have h0 : u % b < b := Nat.mod_lt u hp
    have h1 : u / b < b := (Nat.div_lt_iff_lt_mul hp).mpr huv
    have key : u + (R - b) * (u / b) = u % b + R * (u / b) := by
      have ha := Nat.mod_add_div u b
      have he := congrArg (· * (u / b)) (Nat.sub_add_cancel hbR)
      rw [Nat.add_mul] at he
      omega
    have hy : y = u % b + R * (u / b + R * z) := by
      unfold y z
      rw [hq]
      calc
        _ = (u + (R - b) * (u / b)) + R * R * (v + (R - b) * (v * C / R &&& M)) := by
          conv_lhs => lhs; rw [← hn']
          ring
        _ = _ := by rw [key]; ring
    have hym : y % R = u % b := by
      rw [hy, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h0.trans_le hbR)]
    have hyq : y / R = u / b + R * z := by
      rw [hy, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (h0.trans_le hbR), zero_add]
    have hym' : y / R % R = u / b := by
      rw [hyq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h1.trans_le hbR)]
    have hyq' : y / R / R = z := by
      rw [hyq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (h1.trans_le hbR), zero_add]
    change y < _ ∧ (∀ d ∈ Nat.digits R y, _) ∧ Nat.ofDigits b (Nat.digits R y) = _
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ]
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < R * R)).mp
      rw [← Nat.div_div_eq_div_mul, hyq']
      exact hz
    · rw [digit_bound_iff hr hp, digit_bound_iff hr hp, hym, hym', hyq']
      exact ⟨h0, h1, hz'⟩
    · rw [eval_rec hr b y, eval_rec hr b (y / R), hym, hym', hyq', hval,
        eval_rec hr2 (b * b) n, Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]
      rw [← Nat.mul_assoc]

/-- Apply the conversion at descending powers of two. Each of the
original base-b digits ends up in its own fixed-size binary lane. -/
lemma unpack_many {R b w : ℕ} (hb : 1 < b) (hR : b ^ 3 ≤ R) (hw : R = 2 ^ w)
    (D d n m : ℕ) (hD : D = (R ^ (2 ^ d)) ^ m) (hn : n < D)
    (hd : ∀ a ∈ Nat.digits (R ^ (2 ^ d)) n, a < b ^ (2 ^ d)) :
    let conv := Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
      (fun i f x =>
        let B := b ^ (2 ^ i)
        let T := R ^ (2 ^ i)
        let M := (D - 1) / (T + 1)
        f (x + (T - B) * (x * (T / B + 1) / T &&& M)))
    let y := conv d n
    y < D ∧ (∀ a ∈ Nat.digits R y, a < b) ∧
      Nat.ofDigits b (Nat.digits R y) =
        Nat.ofDigits (b ^ (2 ^ d)) (Nat.digits (R ^ (2 ^ d)) n) := by
  induction d generalizing n m with
  | zero =>
    rw [pow_zero, pow_one] at hd
    simp only [pow_zero, pow_one] at hd ⊢
    exact ⟨hn, hd, rfl⟩
  | succ d ih =>
    let T := R ^ (2 ^ d)
    let B := b ^ (2 ^ d)
    have hs : R ^ (2 ^ (d + 1)) = T * T := by
      rw [pow_succ 2 d, pow_mul, pow_two]
    have ht : b ^ (2 ^ (d + 1)) = B * B := by
      rw [pow_succ 2 d, pow_mul, pow_two]
    rw [hs, ht] at hd ⊢
    rw [hs] at hD
    have hw' : T = 2 ^ (w * 2 ^ d) := by unfold T; rw [hw, pow_mul]
    have hT : B ^ 3 ≤ T := by
      unfold B T
      rw [← pow_mul, mul_comm _ 3, pow_mul]
      exact Nat.pow_le_pow_left hR _
    have hB : 1 < B := one_lt_pow₀ hb (by positivity)
    have h := unpack_step hB hT hw' m n (hn.trans_eq hD) hd
    rw [← hD] at h
    obtain ⟨hy, hv, he⟩ := h
    have hlen : D = (R ^ (2 ^ d)) ^ (2 * m) := by rw [hD, pow_mul, pow_two]
    obtain ⟨hz, hg, hq⟩ := ih _ _ hlen hy hv
    exact ⟨hz, hg, hq.trans he⟩

lemma packed_sum {R b w : ℕ} (hb : 1 < b) (hR : b ^ 3 ≤ R) (hw : R = 2 ^ w)
    (n d : ℕ) (hn : n < b ^ (2 ^ d)) :
    let D := R ^ (2 ^ d)
    let conv := Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
      (fun i f x =>
        let B := b ^ (2 ^ i)
        let T := R ^ (2 ^ i)
        let M := (D - 1) / (T + 1)
        f (x + (T - B) * (x * (T / B + 1) / T &&& M)))
    let ds := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ x => x)
      (fun _ f b D x =>
        let M := D / (b + 1)
        f (b * b) D ((x &&& M) + (x / b &&& M)))
    ds d R (D - 1) (conv d n) = digitSum b n := by
  have hbr : b ≤ R := (Nat.le_self_pow (by decide : 3 ≠ 0) b).trans hR
  have hn' := hn.trans_le (Nat.pow_le_pow_left hbr _)
  have htop :
      (∀ a ∈ Nat.digits (R ^ (2 ^ d)) n, a < b ^ (2 ^ d)) ∧
      Nat.ofDigits (b ^ (2 ^ d)) (Nat.digits (R ^ (2 ^ d)) n) = n := by
    by_cases hz : n = 0
    · simp [hz]
    rw [Nat.digits_of_lt _ _ hz hn']
    simpa using hn
  obtain ⟨hy, hv, he⟩ := unpack_many hb hR hw _ d n 1 (pow_one _).symm hn' htop.1
  have hk := Nat.sum_digits_ofDigits_eq_sum hb (l := (Nat.digits R _).length)
    (L := Nat.digits R _) ⟨rfl, hv⟩
  rw [he, htop.2] at hk
  exact (reduce_pairs (by omega : 1 < R) hw _ d hy).trans hk.symm

/-- Prepend a checked block of l edges to any given continuation. -/
lemma prepend_block {b R w : ℕ} (hb : 1 < b) (hR : b ^ 3 ≤ R) (hw : R = 2 ^ w)
    (d l x y last m : ℕ)
    (cert :
    let D := R ^ (2 ^ d)
    let conv := Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
      (fun i f x =>
        let B := b ^ (2 ^ i)
        let T := R ^ (2 ^ i)
        let M := (D - 1) / (T + 1)
        f (x + (T - B) * (x * (T / B + 1) / T &&& M)))
    let ds := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ x => x)
      (fun _ f b D x =>
        let M := D / (b + 1)
        f (b * b) D ((x &&& M) + (x / b &&& M)))
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun z _ => z == last)
      (fun _ f x y =>
        let k := y % 1048576
        let z := x * k
        decide (1 < k) && decide (z < b ^ (2 ^ d)) &&
          (ds d R (D - 1) (conv d z) == k) && f z (y / 1048576)) l x y = true)
    (rest : ∃ a : ℕ → ℕ, a 0 = last ∧ ∀ i < m, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1))) :
    ∃ a : ℕ → ℕ, a 0 = x ∧ ∀ i < l + m, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1)) := by
  let D := R ^ (2 ^ d)
  let conv := Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
      (fun i f x =>
        let B := b ^ (2 ^ i)
        let T := R ^ (2 ^ i)
        let M := (D - 1) / (T + 1)
        f (x + (T - B) * (x * (T / B + 1) / T &&& M)))
  let ds := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ x => x)
      (fun _ f b D x =>
        let M := D / (b + 1)
        f (b * b) D ((x &&& M) + (x / b &&& M)))
  let check := Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun z _ => z == last)
      (fun _ f x y =>
        let k := y % 1048576
        let z := x * k
        decide (1 < k) && decide (z < b ^ (2 ^ d)) &&
          (ds d R (D - 1) (conv d z) == k) && f z (y / 1048576))
  change check l x y = true at cert
  induction l generalizing x y with
  | zero =>
    change (x == last) = true at cert
    rw [zero_add, eq_of_beq cert]
    exact rest
  | succ l ih =>
    let k := y % 1048576
    let z := x * k
    change (decide (1 < k) && decide (z < b ^ (2 ^ d)) &&
      (ds d R (D - 1) (conv d z) == k) && check l z (y / 1048576)) = true at cert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cert
    obtain ⟨⟨⟨hpos, hlt⟩, heq⟩, htail⟩ := cert
    have hd : digitSum b z = k := (packed_sum hb hR hw z d hlt).symm.trans heq
    obtain ⟨a, ha, h⟩ := ih _ _ htail
    refine ⟨fun i => Nat.casesOn (motive := fun _ => ℕ) i x a, rfl, ?_⟩
    intro i hi
    cases i with
    | zero =>
      change 2 ≤ digitSum b (a 0) ∧ a 0 = x * digitSum b (a 0)
      rw [ha, hd]
      exact ⟨hpos, rfl⟩
    | succ i => exact h i (by omega)

lemma trivial_path (b x : ℕ) :
    ∃ a : ℕ → ℕ, a 0 = x ∧ ∀ i < 0, 2 ≤ digitSum b (a (i + 1)) ∧
      a (i + 1) = a i * digitSum b (a (i + 1)) :=
  ⟨fun _ => x, rfl, fun _ hi => by omega⟩

/-- Prepend a checked block of l edges to any given continuation. -/
lemma prepend_hex
    (d l x y last m : ℕ)
    (cert :
    let D := 16 ^ (2 ^ d)
    let ds := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ x => x)
      (fun _ f b D x =>
        let M := D / (b + 1)
        f (b * b) D ((x &&& M) + (x / b &&& M)))
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun z _ => z == last)
      (fun _ f x y =>
        let k := y % 1048576
        let z := x * k
        decide (1 < k) && decide (z < D) &&
          (ds d 16 (D - 1) z == k) && f z (y / 1048576)) l x y = true)
    (rest : ∃ a : ℕ → ℕ, a 0 = last ∧ ∀ i < m, 2 ≤ digitSum 16 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 16 (a (i + 1))) :
    ∃ a : ℕ → ℕ, a 0 = x ∧ ∀ i < l + m, 2 ≤ digitSum 16 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 16 (a (i + 1)) := by
  let D := 16 ^ (2 ^ d)
  let ds := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ x => x)
      (fun _ f b D x =>
        let M := D / (b + 1)
        f (b * b) D ((x &&& M) + (x / b &&& M)))
  let check := Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun z _ => z == last)
      (fun _ f x y =>
        let k := y % 1048576
        let z := x * k
        decide (1 < k) && decide (z < D) &&
          (ds d 16 (D - 1) z == k) && f z (y / 1048576))
  change check l x y = true at cert
  induction l generalizing x y with
  | zero =>
    change (x == last) = true at cert
    rw [zero_add, eq_of_beq cert]
    exact rest
  | succ l ih =>
    let k := y % 1048576
    let z := x * k
    change (decide (1 < k) && decide (z < D) &&
      (ds d 16 (D - 1) z == k) && check l z (y / 1048576)) = true at cert
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cert
    obtain ⟨⟨⟨hpos, hlt⟩, heq⟩, htail⟩ := cert
    have hd : digitSum 16 z = k :=
      (reduce_pairs (by decide : 1 < 16) (by decide : 16 = 2 ^ 4) z d hlt).symm.trans heq
    obtain ⟨a, ha, h⟩ := ih _ _ htail
    refine ⟨fun i => Nat.casesOn (motive := fun _ => ℕ) i x a, rfl, ?_⟩
    intro i hi
    cases i with
    | zero =>
      change 2 ≤ digitSum 16 (a 0) ∧ a 0 = x * digitSum 16 (a 0)
      rw [ha, hd]
      exact ⟨hpos, rfl⟩
    | succ i => exact h i (by omega)

-- Path data from @PythonProgrammer77.
-- https://github.com/PythonProgrammer77/open-math-agents/blob/23756ba05bdfe5136a9f99e26f123fefb549c955/supplements/2026-12-28/harshad/b7.path
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem survives_7 :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ i < 2046, 2 ≤ digitSum 7 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 7 (a (i + 1)) := by
  let x1 : ℕ :=
    0x8113d355bcbacdeb2f2cdf00613005e4bb1bc00e7d26ec4412d47fb87597d4ce840ac79976dcc9ad0c2108b5e3f3427315ddd921246506d484b601f4ab12a153603fdff291804e115f5927f31c0fa0f889c980b90f4b5a07b43054f1c9f105f738d05ae41c5d28f90931704312ed83ef2e8889ce78c2e5d889cda3bf7607fafc1bb942e82baadc260c106d27df09b3063abbc47411e4e5604afe860cc6526fbc86ac261c72809a5b98596be92a2acd89716d1a7d6e1056391cf641f94dded0289637df5f3f0028335b0bf24fe151cd1cb5b4601283bce46b827c4a99236a8466334a8b62d1b0788399adc7624af08555df2a3d841c11f802883760243cf26c846ca48b71fdb11c4af958f810a1ae579c3de262a11650277967dbff2113c1d24c1f74884b9a505b1ce183b1a790559f1653f7759a9f4486110972e4b265ae0c8bf98ebf2e9e33ba5e92d4cb159775389dcd2574df196b51164c9a4b12be363aaec63ad50820366f273669bf16b7a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 7) (by decide : 7 ^ 3 ≤ 512)
    (by decide : 512 = 2 ^ 9) 11 360 1
    0x00ea000ea600de000e2e00eb800e6a00e2e00e1c00e3a00e0400e8e00e0a00dce00d6200df800d9800d3e00db000d5000da400d6e00d7400d6e00d7a00cb400d2000d3e00d0200c6600d6e00cf000cd800d1a00ca200cc000d3800c4800ccc00ca200c7200cde00c9c00c8a00bd000c8a00ca800bd600c2a00c5a00bee00c4e00c2400b9400c1200bee00b7600b8800bfa00c1800b8800bdc00bb200b6a00ba600b6a00bb800b4c00b2e00b2800ace00b2800b2800b0a00b5800ac200aec00b6a00b8800ad400b4c00ae600a8600a9800aa400a9800a8000a2000aaa00aa400a62009f600a2c00a2000a74009f600a1a00a1400a1400996009f000990009de009cc009ea009e40097e009e4009a800984008ee00978009360093c00948008fa009180095a0091e008d0008f4008be00930008e2008e8008b800858008b8008c4008ac00840008b2008a600870008be008820085e008280081c007f80080a0081600822007ce0080a007e0007bc007a4007d40078c007a40076e0077400774007aa0078c007560072c0073800732007320075600780006fc006c6007500072c006c00072c006ea006a2006b4006fc006d8006a8006ba006a8006a8006840060c006660065a006960062400630005c400630005e800606006180065a00612005ca0060c005940056a005a6006180058e005a00058e005a60057c0057c005640053a0052800546005520053a0053a0051c00534004f8004fe00546004d4004e6004ce004c2004ec0048000468004860047400480004a4004800046e004620041a004800042c004260040e004380040e0041a003e4003ea003fc003ea0040e003c6003e4003a8003ae00396003a2003960038a00372003600033c00336003360034e00348003360032a003420033600312002ca002ca0030c002f4002ee0028e002c4002ee002c4002d6002a6002a00027c002ac002820025200270002640024c0025e002880023a0022e00210002280024c001fe00240001ec001e0001f8001da001c2001f8001e0001f8001bc001bc001800019800174001860017a001800016800144001860015c0016200162001440014a0013200132000f60011a0010200114000f000102000f6000f0000ea000d2000e4000ae000c6000c0000ae00096000ba0009c000780008400078000780006c0006c000660005a000540005a00042000420003c00030000360002a0003c0002a0002400012000180000c00006000090000900005
    x1 1686 ?_ ?_
  · decide +kernel
  let x2 : ℕ :=
    x1 * 0x1f1230c6f416330861c3e29457f63d6e88312b6d41a1553ba22f3fb266e6ce9d99eb0874895ea44f4d8d2cf363a1f0412c555ebb8fe0a5f378dcb54d0e5828bd0a8899195fd3d0f2362e0415068653f1e1472744e87c0852e8706b7d1aa8ae2cd3cedbd3c1bb1214f0daa4e94a4add3b8723e00f2253439e84e91e9b468e6d9180ce8801aa55ac5d6328d8992cc50629ab49f22d84037131c42465183163d9272c60c7b8f73cba9f4de2fbced2009fb1abef358edc47774679d321c6fd84178a38f2956d8088d85583d65e12931a59041caf0bf011d16dd320b6cad09052e2d253eaeda52b932d07a13b798872bd86269368287002ad6b5636e6342e737c8e4883c11297ebf4e597420f632fb2b41d8e19b8bbb777bfa574c4b7bdb830c0a6a5db2a26072a5ac88a4b75ca6b12dce07302da618af07c2ae3f0243fce77d46a5b7ef194dc56f56d7c617fed02ee8cbeee5db34c6eabb7218b83fa45944e3afd6548193bde7d59fc84f3cf60e1163c7ccde6024ecd330465c78d4c6e99a2adc862d0596f3d6e9373e8f36b22c910ca4e5a3a98f9d83b5420d3971fce55e2ceab87f967d283b6cad3f76c8aa1e875d97b4d8ead634afe6e6f6362ac5d23ab901f8f9beebf6ff422318cf627d9e4ad28607d18659e665706c94f6a6c38f31d7e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 7) (by decide : 7 ^ 3 ≤ 512)
    (by decide : 512 = 2 ^ 9) 12 360 x1
    0x020e802184020640202202094020ac020a6020340207c0204601fe001fd401fd401ef001f8601fbc01f4a01f0201fda01ff801f5c01eba0203401ef001f6801e5a01f3e01ecc01fb001f3201f5c01e8401e9c01eae01ecc01e4e01e8a01e7801e3601ea201f2001ed801ed201ea201e5401e5a01ef601dee01e7801e4e01e0601d4601e3001d7c01d5201d3a01e0601df401d8e01dd001d4601d5201db801ddc01d7001dc401cc201cd401d1c01c6801d0a01d0a01cce01d3a01d0a01cda01c8c01c6801caa01cd401c6e01c1401d6a01c8c01c2601c2001c0201c3201c4a01c0801b4201c6801ba201b4801b6c01c0e01bb401bde01bde01b9c01b4801b1801b6c01b9601bba01ba801b7801b7801ae201b2401af401a9a01aca019e601a9401aee01a0a01a4c01a6a01afa01a9401a5e01a2801a4601a0a01a2201a04019fe01a7c019ec019c20198c01a7c01a3401a280192001a4c0192c019b0019c201950019680195001986018c001896018de018d20187e01944018900196e018ba018e4018de0188a01878018c0018720188a018c001890018b4017e80189c0184e018540184201776017820182401824017dc01842017f401830017d0018300176401818017640173a017820166e0168c017460170401656016aa016e001788016b601764016da0168c017280168001644016b6016b6015ea016320165601626015a801650015d201674015c60162c0161401578015c0014d601614015cc0158a0159c0157e015cc015ba014fa01584015cc014d0014b2014a001536014580152401488014b2014e8014d0014b80145e014a6014940148e013d4014760143401422014ca013aa0146a0141c0147c013920144c01440013a4013ec013b6013bc0142e0136e0132601332012c601356013740133e0133e012d2013080130e013740132001362013200127201296012ae0121e01272012c6012300124e0127e0128a0128a012ae011fa011dc012060121e011ac012060118e011d6011b2011b20118e0118801140011a6011640119a01146011be01104011460115e0110a010b601074010c20110a01158010bc01128011280109e0107a010560106801050010b6010d4010260100e010c2010d400fd80106800fb40104a00ff60104400fea00fcc0102600fea00fde00fc600f4200fd800fb400f3c00fb400f6000f5a00f7200f2400f1200f2a00f0000f4800ed000f3000e1600eca00eac00eb200f0600e5200f3600eb800e88
    x2 1326 ?_ ?_
  · decide +kernel
  let x3 : ℕ :=
    x2 * 0x4e929bf0cf77bfb58fed67c5e9261a7a3e52f45b6403b693489133dd6c6c1dd6a3629a82c8f281255585021a5bd7538efffe80f3b7227d8c9b4e9e5cc3408eb53094dc65fe1aa3657c50a7f3e754c31dd205370992fe33d636915ef7c4d5565dd2ebedece6c61a687eaac2a2381e28d9e775bbff7dc5b0e1cbc354a9d91dbff446f50200f6c0f78fe3999069649efb78db78d42fc433bd9ae6eb59ce5e6b074f044aa6a3e38f489e639108452371bf898a1d686887897bc29923da77cdeea9d454d27a18f9b543bfeed9750a4c02d784c76255cab974d833b88110309d7b50835bbcb96050c1fa572823be389ffc322300d3aec4ca6164becbcbb24376ae6032c16d7612f8c0844a5acbff5824bf5342a35e5c65a2897a46e171deffa51f74d76b6c6746bb54aad12f76e6074e90760bdd4ab516316491f63a4f8b301aa9a274207dbca8a589edd2d1373a3f23ce441a5c1679fac334af091b8385b18529b30d912b546a01f60f368acd3ce00ea55aab1b9543d10435d6ae5c181e3f3d9873014c81a6835cf9ad426ad9d753b1a191685f484a677fc8e39ac28bfad4433e6224286695d46ffde9ba97e31ecdd6a46616d30a022e0ef9e22e0b3bdf7628650247018fa901403776ce88488655a4ebb3853912116a819544b8e7d46eb03241f0c48dc111ed88514b1469339d4a9380bce4f3d7a27887f314fd23b90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 7) (by decide : 7 ^ 3 ≤ 512)
    (by decide : 512 = 2 ^ 9) 13 360 x2
    0x0332a0342603474033ba0339603366033900337803348033e4033de03300033240334e032a6032a0032d603210033c0032e2032dc032b2032580333c03204032e80330003264031860320a031d40324c032be032220326a0327c031ec03300032fa0326a03162031b6030c6031aa0316e031080318c0308a03000031020316e0318c0328803096031380309c0304e03066031080300c0307e030d8031020312c02fd60306c03084030ae030420300002fbe030000302402fd602fa602ee002fe80303002fac02f1c030180302402ff402ec802fb202f5e02f4c02f8802ef202fd002ef802ebc02fac02f7002ece02e5c02f8802f6402d5402d9c02e9202d9c02f2802d0602df602e3802e4a02e6e02e7a02dc602dd202de402ca602da802e2602e6e02dba02cac02d7202da802cbe02e0e02d4802d5402d0c02cf402cf402cee02c6402c4602cdc02c2202c9a02cd002cee02cee02c9a02d1202ca002cee02cb802c7002b4a02c5802c5202bb002ae402bc802b3202bc802b6802bd402b7402aa802baa02bf202c3a02b0202af602afc02b3202a9002a5a02aba02b4a02ade02a4e02ab402ac6029fa02b3202a1802b8002a3c02a66029f402a6602aba02a5a02a4202aa202aba029dc02a0002a3002910029b20299a02a0c0292802904029ac028a4029a602a1e0291c02a00029100294c02898028b002892029e20297c0286802916028aa02958028bc028800285c0288602838028aa027c00276c027f002892027ae02796027720274e027f0027d20286e0275a027600274202790027cc02772027000274802628027a8027360283202718027540265e0266402706026f40266a0265e0259e0263402640026e202628026220257a025d40261c026a6025ec025da0257a025c8025800254a025b6025aa025bc025380257a0247e025260257a02538024d202514025c80263a024c60250202544024c6024660242a025440255c0241e0247e02436024240252c0240602490023d00235e023ca023e802418023ac023fa0243602394023a602334023d0023b8023ca02370023ee0234c023ac022c8023ca023640232e0239a022380232e0237602286022f80224a02328022f20231002238021a2022f2022c202262022500217202100022680221a0225602232022a4021cc021c00222c021cc021a8022140218a0215402130020be021b4021e4020be02184020b8020ac020d0020f40217e02130020f402112021240214802058020e2
    x3 966 ?_ ?_
  · decide +kernel
  let x4 : ℕ :=
    x3 * 0x45dec213965be50d720406ce0601e15de95bd29e3746513fabd95b54a018318798f9c86801ec9450e78ec31091d89b4e75f274b08cb62d741852a7106484275f6f00644364de3f3d99678364a5438fef4b13b3f583d050dbf06c6b070cce5a1a2ff9ac141010337409a6573f8d18c75605b80f804a6e9414ad3ad1b8aa2a56071f4ed561b432d0954466f7c8d0abfffa8625308fb66e0a0d002fa0f6c405e338a7bee960f36b2bd518b59ef72b2b93248de32b814be42cbf547c6f59e227a8f5bc670a237452a2b21f5818354caac2f5d6cde0f6baf3f8ffbb7c24af799c15371453b1fab2e91b1c9b01e4b399e7c515973c14606a8778a07cf313b9c49d6698f86bdbe626211420171705ce2f573f534c8b77449450ff6fa1b35736855b1ea0f204dcaf08bb63ec29ce1155fe32233ba0b456102cbb40d21adc5f34112ca773bc29cbd4654abecece6240bcc43084dcab902dd906666709e36824c0b7eaeaa215b4b140bb8368298f4ff432a07789e294dc483a8a17399c179acc76d5050b28609b02e6a5f1386a6e179533e3dbbc5d709e3c8af5950e9260ff19c30a4a88dccffbf1c7caad03ec84137a94dc90edd7fe028b801e5be1440756d50387d58d66ef9546f592c7009faa1d453ce5b4d0c2ee4a5e52bbdfa60f4d078ef34a3bb4b045a173848e7be13033980c7db6e8d78202ae25ddafa9a10e0b6644d56b216eaae0c614c50a1bded8e6f6a34c662fe65487108ff8ce1173a5d6264c6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 7) (by decide : 7 ^ 3 ≤ 512)
    (by decide : 512 = 2 ^ 9) 13 360 x3
    0x047fa04908048360485a047e204770047b2048c60474c04788046f8047a6047c4047b20488a0478e0487e04650047b80470a0478e047be047640475e048540462c0460e046e0046980468604602045d8046200451e0464a047220467a046560462c04698045a8044f4046320453c0459c045ba0453c046bc045f0044e20454804566045780463804536044ca0455404584044f404560044ca044ee044d004578043fe045d8044e2043fe04518045540450004584044280441604410044a0043f8043920432c042900445804446043920431a0441c042e4042ba043c204362042cc0418204248042de042b40434a042f004368042a2042ba042540426c042d20426604266042d804230042ae041dc041d6041f4042060421e0427804134041ac04224041e2041b204272040e0041a6041f40413404194040920418e04116041580411004098040fe040b6040b004086041e2040aa040c2040a40404a04020041400406203ffc0408003ff60415e03ffc040e603fcc040620402003f0c03fcc0401a03f5403eb803ff003d5003f8403fc003fc603f6603f1203f1203e4003e7603e8e03e0403fd803e4603eb203e8803e4c03f2403df203e7603dbc03e3403e1603f1203da403e5203e7603d8003d0203ea603d2603e7c03c9c03e0a03cfc03d5003e1603d5c03df203c8403c0c03cae03d0803d5603c6c03ce403bf403cc603cd803cde03d2c03ca803c4203c3c03c4203c4e03c3603c8403c1203b7603b4003c0603be803c0c03c3603b9a03c4e03bdc03bfa03af203ad403a6203a9803b2203b4003b0403aa403ae603a9803b0403b3403a5c03abc039a203b6a0395403af803a0e03b4c03ac203b2203a3803aa403a32039a803b0a03a9803a2c03a1a0394803a7403870038e2038b80395a03936039000390c03a2c0394e03a02038ee0394e0375c0390c0393003948038f4038d60394e038ee0384c0387c0392403900037ce0389a0379803834037e0038ac0372c03642039240380a036d80376e037b6036d2037ce036ea0371a03816036a20368a03774037c20373e0367203744036ea036e4036fc035ca035e203744036c0037680366c0361e0360c03672036540367e036cc03726035b2036420365a03516035160370e0350403594036840357c03552035e8035820365a03594035460357c0356403510035880355e034da0345c035160349e035400347a034800353a0355e033fc033f60349e03444034b60342603468033e4
    x4 606 ?_ ?_
  · decide +kernel
  let x5 : ℕ :=
    x4 * 0xcb7594f8658d692d5162cbf9b2b59c5de29fa8201fe8cc64d7b75e11a4d13404692573a4ce195d323ed1d716c6dc26a9dffbe39eb0d16b2461d8e9f5760d6fae588740fc1ce032959168aba006bc61be2e66d010adccbba9d07df5c5932af71e5edc6e508121a195e839993684d4d7e0aff3977a5677ac62e368100c1f1d4878168b7064df4a79b572ddc6c55164ff26befa2f9d6d63d4d6b758023956d4e90f594828e149c4e955f6c7e6baafeb8b59a3ae0f24da8a4c3e804e79a0c5cc3b29d968af1a144cc3c440094abec6a428e672e372a30896c0d3d3ddffaf933daebebd6520656b2fadd5384d0e85df4c6566eb3796b3f61ae072f5f38158bc66d1fbc98fbe7241feb4fab60b2e25d0c19b4c61415d44316f97a9e84bdefb5022891373afbcdb5d8ce647f63ca1f3af8e841ca7383ebcbef25d9f203db71c1e55b575f2240384507654c8f2dccf7e76d323027be72556cadbd5465ef4f3e0b1b7280d7db1b5d79637cb6f59dfdaf67ba25889fe61eb95eb19fb8a8936c5323f3044e1cc70297f5321e9cf865f1a7ab1dafee8bc8636bbb0cfb24ff2ccd6574719c93dfcdf4a632459e02352102839dae821e2ef528e5c87835710b24b4aceb1767316da56e7e8eb54ff38ed39c9f9dadd9888c27ebf509176535ac9e6edbb167590b7d3327fbfdaae9b041faef2a16dd14d7680a04fc156c8f52ee1fc2aa1b683e9a1d7a5f638d4f11f17819d0e49e40c3dbb03882432b556860f768894e9fc0b6052a32da60f0fc2b82b0700e8f3b665de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 7) (by decide : 7 ^ 3 ≤ 512)
    (by decide : 512 = 2 ^ 9) 14 360 x4
    0x05e5605dfc05bb005be605d8405cb205bec05ca005d1e05bf805c7c05d1205d2a05b6805c3a05cf405bce05c4605cd005afc05cca05bfe05d0605bd405b9805bc205b4405aae05a8a05aa205c3405a8a05b9e05c2e05c7605b2c05bf805a9605b3205b6205a5a05b1a05aba0599405a2405a4e05a7805afc059ee0586805b3805a9c059fa059b2059e205b7a059280596a059be05886059be0593a05850059d60595805a6605a8405952059f4058aa059b20592e059b8058e60598e05916059280592e05928058740589e057d2057b4058b0059880598e057c605814058ec05796057ae057d205706058e605688058380579c05808056e805802057780582605610056b8056be056dc05778056fa0561c05550056ac05658057ae0575a05616056be056e20567005628055a4055740553e057060558c055e005448054960554a05586055fe0558c0556805460054b4055080546605448054c6054d8054de0550805562054f0054fc0554a05382054060557a05400053ac053ee054cc0542a054a205418054a20539a0531c054600548405484053640538e054900537c053e20533a0527a0531c0537005358052aa051720534005268051f60535e052f205136052b0052d40533a0526e051ea051ae05394051f0051a2052c205280051e40513c05136051ae051fc0517e0532205208051a205202052320525c05250051e4051ae0510c05106050a604fc2050700511e050b80512a051cc050520504c050ee0503a0500a050be050d60508e04ff204fe6050160506404fe60504604fc204f50050400504004fa404eae04f1a04f8004eea04fe604fbc04fce04de204f8c04e3004f5604e7804ed204e8404e7804e4204ed804f2604f6e04f3e04eae04f0804f8004ef004ce004ec004e1804f1404d3a04db204d7004dd004e0c04c9204d3a04d1c04d8e04d3a04dbe04c3804e6c04e8404bf004c5604c8004d1604d0a04cce04bc604d3404c8004d5804cb604cf804d3a04c9204ca404bcc04c4a04b9c04b9604b9004d6a04bfc04b8a04c5604bba04b3004c3e04c3e04b1204aa604b8a04b9604b4204ac404af404a7604ab804b5404cda04a7004b2a04afa04a22049b004a6a04b2a04ac4049f204ad604974049e004a0a048f0049e00495004a3a04a3404a1c04a46049ec04a1604ae204b1e0494a049b004ab804a04048f0048d2049e00495c04962048ea049b6048ae048b40483604836048cc047a004872048360483c04806048d2
    x5 246 ?_ ?_
  · decide +kernel
  let x6 : ℕ :=
    x5 * 0xa857132463da0ed7a0168b95ce8f54e400102893c6cd7bfe575c35a68356665f5bc556b28330deaf1d6f0b50ffac14d900fd40b9b66f5dc6da28e90c0018ed0d4199496c5c1f42214a86f71786fd8792d03cd2600f08c8e1612ca1eecddbaa71c80aae952fb0c29e56910a7b197bd50ecafa17733932ba6d63209ef622a56ef578548440f4ab9ce80d96ca515084ba77da62f9cb653e10764da565adb516387a57ad4a68df2b8c47b4e63ea9a24a312424295079b52301ddb7d956d8ce88f8398168e155f3dbec10512ebcc7a58a7b966d37f8f5c7d7353c0fe373c47ce51e4294e8405d3bde72ec586f033764bed43c434bde339ab4d8d0825365eb23279b3cd74ac6f283a8e6c5c44ff987ed9016e74e88d235aa1e3fc095421d47ea2b6a2bf9afb164c21981bdb2c66c41945e40e6d9631103b7164d53fafeb2a51dca402994fae1f8e24ccf1b9080a7ba0edc03a861a9648ad30a597df855c3f8e09f90305c9ce46d790e32db7dfbc9fc7c8444eb8206e311a63fdd627c546b5eb6c88bb54f98000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 7) (by decide : 7 ^ 3 ≤ 512)
    (by decide : 512 = 2 ^ 9) 14 246 x5
    0x06b5e06b8e06d1406b8206a9e06a5c06a4a069c006bb206b3406ab006d0206ac206a6206a9206ace06b5206b8206ac8069ae06b9406a68068d60687c06a44069d206a08068be06a9e06a7a069ae068be0695a06b22069f606954069b40694e06a0206978067da069480697e068dc0689406774067e00675006894068a006906069ae0687c06882068fa06708066d20687c069c006810067b60667e06858067c806882067f2068dc0680a0681006720067920667e0679e0672c0679206750066cc067e0065d60666c067bc0668a066b4066c00665a0666c065dc066c0066c606642065940660c0658206564066ba064b606600065fa065b20661206468065be0655e065be06432065dc064fe0648006636064bc063c0065880646206570063c0064ec065760637e0648c064c8063b4063780631e06504064e0064680653a06594063e40648c0655e063cc0649e0636c064920630c0643e06312063f0062c40638406288062be062b80643e063a2061c8064020631e062f406384061bc06336062b20629a062700624c0631e0632406240060c00623406228061680635a0618c062d0061800617a061980615c06150060d2060e4061500614a0624c060ea0608a060540619e0616206162060960612c060d2060de0618c060060603c0619205f8e0611a05f1005f1605fa005fe80606606090060a805fa005f6a05f1605eb00600005ef8060420600c05fe805fa605f1c05ee605fa605ece05f280600c05eda05f8805fd605e5605f9a05f0405db405e3805ec205e8c05da205ec805f8205db405d7e05da205d0005e0205ed405e1405dc605da805d3605e8605e0805d5405ce205cf405e3205d78
    x6 0 ?_ ?_
  · decide +kernel
  exact trivial_path _ _

-- A verified 8042-step path. Each checkpoint multiplies the previous endpoint
-- by the product of the multipliers packed immediately below it.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem survives_11 :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ i < 8042, 2 ≤ digitSum 11 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 11 (a (i + 1)) := by
  let x1 : ℕ :=
    0x4128d88c1d0b66107387547889af43d87784b947d29060e8a2bbd7e31b76517b1da9db8c3975aa1aa4b2e1454e9fc1ec09435db4402c1928c3a160c00e964fa50163212f5fd295fc9204dea281f1ffc84076760333a4d4f210eb1344b6fb9ad594ae3f586655f229dbff2020931983080460c816815fcb7e12c4a5511e6fdabdf8b62b6f6db3e9eb48035fe77db6abeb34aecc24015c2207d432363fb47dae940000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 9 170 1
    0x008e80088e008f20085200848008980088e008c0007f8008520083400870007ee007bc0080c0082a008340078a0074e0079e00744007e400780007300073a0071c0079e006ea0070800708006e0006fe007080068600708006e0006b80065e006360067c00668006a40064a005fa0069a0064a0060e005c80060e005d200564005e600564005c80051e0058c005780055a005aa004ec0055a0052800550005140052800500004a6005280050a004a6004560049c0047e0046a004560046a0042e0044200424004420041a0041a003ca003ca003c0003d4003de003b6003de003980035c0037a003700035c00370003480033e003480033e0033e002da0030c0035c00316002e4002da002a8002bc002b200276002b2002800025800258002440024e002620024e0021c00226002080021c001f400208001d6001a4001c2001ae001b80017c00186001720017c0016800172001720013600140001400011800118000fa000e6000fa0012c000dc000e6000c8000be000b4000aa0008c000a00009600064000a00005a00078000640005a00032000320003200032000230002300019000190000f00007
    x1 7872 ?_ ?_
  · decide +kernel
  let x2 : ℕ :=
    x1 * 0xcc67880ab9b3388c5c301d699ce94ae6a108b93342db0a4dd1cbb544b7622c479d679029bb9e60101b18fcfa408c23c4200a8cfb8e56ef0e868af57b94508a2ab4947325e290989c0fb078c1127bd8da3a7c76eacc08207ab077cc9f592ef2aaf45cd766b5fcbd43f66f149cbe622080c400db37994b5b80155180c6e7773927d5789ff3b15c5bbb2967bf291bfbf7419c7556201f740d6a0a0fe13655d0ae602f40d4de3c60c7c9dec82f1c5f430519b7806ae0793f303dba15be0d613cfedf7ca960c669305f549a44dfa0da53458bde5d000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 11 170 x1
    0x01400012fc013ba01324012ca013ba013d801342012ac0130601388012f2012a20128e012a20131a012c0012ca012e80123e0123e012c001324012020125c011c6011e4011f8011b2012340118a0111c011a80118a01144011bc011760112601108011260109a01130010b80105e010680100e0104a010e001054010e000fdc00fe60105401072010360100400f9600f8c00f780102200fdc0102c00f460100e00f6e00f0a00f5a00f8c00e6000ece00ee200eba00f3200eba00f3c00eb000e6a00ec400f1400e9c00e4c00e6000e4c00e2e00e4c00e7e00e9c00dd400e7400e1000df200da200da200d8e00d5200d3400d5200d2a00d2a00da200d3400d1600d3e00ca800d4800d5c00c4e00ca800c6c00cd000c9e00c6c00c6c00bd600ca800bcc00c1c00bcc00b8600c7600bfe00bea00c5800bf400b9000b0e00bfe00b5400ae600b7200b5400b1800b4a00af000b4a00ab400ab400a9600aa000a5000a8c00a6e00a0a00a6e00a46009e200a4600a5000a3200a4600a00009ec00974009ce0097e009ec0097e0097e00992009880096a0099c008f2008d4009920094c008e80091a0087a008ca
    x2 7702 ?_ ?_
  · decide +kernel
  let x3 : ℕ :=
    x2 * 0x1efbb7640aeff15fd3a91e378418d94c4c48b036723304a7b558792b358e391e2b5c8fe01cb02096c5ed9ca6f2ce8ba66251805289563a06ebe062e9364a43aff20cfcb417348e3f60a567d18d604a16c331cbacb5b56d92527685f0f22c5cb90733028a0681d86be63d3123de862aa8b87f814428d6d15b8da6fa8304065ba3b0a3cb5d4ec92315f4b33cb96d098dae6c29d07c37e9d0aeec8a71cc1747bc2b2760d6908fe20b6d44e8b16fb186ee302b861a1727e2f9bd67fe307b830024bed5fe706076a3bfec5ca1f2d157a33fcb2f141e1fba88f8db26a139e6de988d084e2e6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 11 170 x2
    0x01f5401f8601ef001f5401f9a01efa01e1e01ed201e6e01e8c01f0401f2201e7801f2201e6e01e8c01dba01efa01db001e8201e0001d9201e7801e8201d1001dba01d8801da601ca201d0601c9801d6a01dba01c2001d1a01d9201cc001db001cf201c7001c2a01c4801c0c01c5201c2001bd001acc01c3401ba801bf801bda01bda01b6201b6201bf801b6c01b6c01ba801b8001bda01b2601b9e01be401b3a01a6801a9001aae01b0801ab801ac201a7c01a4a01a40019f001aa401a3601a9001a5401aae019e60197801a0e019aa019b4019be019320196e0190a01932019c8019280187e01932018600198c0186001860018e2018d8018ce017f2018240187e017f201842017de0185601824018a601824017d4018380177a018ce016ee0178e017ac016c601770016e40172a016760178e016300170201676016ee0166c0164e0169e016c601630016d001694016c6015ea0169e0159a015ea015cc01644015ae01568014aa015fe015ae0159a01496014fa0159a0163001536014fa014e6014b40152c0152201518015220143c014640141e014a0014e6013ce014a0013240144601400013ce
    x3 7532 ?_ ?_
  · decide +kernel
  let x4 : ℕ :=
    x3 * 0x202ed8c9310806161a89f8279a53eee00f4be9a4626b933aeba565f4b9d26ffdb1d83e0b55721df6fa6a0d10b0751af946fa73b65123d947508d11146d44ab2312f8d64ad8dd56e9e9a73c962d35c34cfee78c5ee1a1e67e05bccdb6b330ea861608e9bc207deb4184375132f211c11ccbd395a0f973c218c75e8a1abfe21dd2552800d2c9f1ae48818bfe6a8526d2c4e5f4f7229a2f619211511c0619a5e46c028adbaf9a0b58b9646685317d88a87f81d657f55172ee743313f6dec559a9acba7a3f94e5fd8344739ecbbb340c3921b44098f01cda222009704ed5e7af171d08cdd3210fe96d6a091396d14ef93e4d80000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 12 170 x3
    0x02bfc02c4c02cba02cb002bca02bac02ab202b2a02b4802b4802a5802a1c02ad002b1602a6c02b6602b3e02a4e02a4e02a58029a402a620291802a4e029ea02a9402a080293602a580291802a80028c8029f402a580297c029c202968028e6028be028b40290402896028960281e029720280002936028960290e02878027ec0279c027d8027ec02792027a60277e027d802814027420279c0276a026f2026f202832026c002710026ac026e80263e025bc0268402698026a2026ac0263e0256c026980263e025760265c02576024d6025e402670025760267a0251c0260c02404025f8025d0025080242c024ea024ae024e00253002526024360231e0245e02364024cc0247c024f40240e0240e023dc0238c02422023b40235a0233c023d202332022e20238c0236e0236e0240e023140242c02256023f00229c0229c0229202378022380222e021e8022d80229c022560222e02206020c6021d4021fc021ac0222e020d00222e0218402080021b60212a020ee020ee020da020c6020c6021160209e020a802080021020209401fc2020c601fae01fa401f68020940204e0201201fb801f8601f9a
    x4 7362 ?_ ?_
  · decide +kernel
  let x5 : ℕ :=
    x4 * 0x101ad5887d9b9303ef91cc4723472e5a9cfe3f9705ed5b089e3703e571c604d71838874b56323c7d07029efaf288bcbe9c789dafd55935aa59807da0d5bb4d1426ce79e73a3fddf607a637f351319bdf1612b3d9370ba878a9e0fabce6e5687cdb0e4b736b0e2c783465a8a75579a607c9fce93f3c8c5ceb09dfcad06164d2cfac3e9e3c5afd5a73bc0ec45d4692cc17fa3759723cacaf08c9f3c59456a545328a26e0c49db9e66f05680b59274c8bf9e4021a37e9cf2e60e04d4b6c6ab83e9b558c3234c9b23b6a7dc53211e2fa5dc68773f156d14c73128ff5e40df6ac4211f16ed5d063bb26e7c7c1d3cb20dfb23ed78dc421904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 12 170 x4
    0x037e6038ea0389a0380e0394e038b80375a0384a036f603778036600398a036d803872037f00370a035fc0375a03840036b00364c03610035f2037140369c03700036420352a03584036ba035d40366a035de036ba0369c035b60369c0353e035f20356603606035fc034300366003566034760360603598034d0035b60337c034a803462034a80335e0348a0347603476034800349e033e0034580352003372034b2034120335e0330e0335e0334a033b8033ae03354032b40328c03282032dc032c803322032aa0332c032be0326e03200032b40326e031ec032960328c0317e031d8032320312e03156032f0031060307003192031ba030ac0305203124030d40312e031ce0316a0309803174030f2030c002f76030980302a031100300c0301602ff802e9a02f9402eae02fe402f6202f9e02f7602efe02f4402f3a02eb802e7202ef402e9002ff802e7c02d4602ddc02f6c02e9a02d7802e5e02e0402db402ddc02e7202e6802e4002cd802d3c02e0402e1802d6402d5a02c2e02c3802c2402da002cc402dc802d1e02cce02d0002d0002d5002d5002d3202b9802cec02c6002bde02bde02c88
    x5 7192 ?_ ?_
  · decide +kernel
  let x6 : ℕ :=
    x5 * 0x14f805f40c56211fcef17bab48e5f56f95aa73c8249215a8f91fed92bdef227bf1efe51fb2504e167f955ed6a2e47255c17cf1c4f0e804e039a09f23d6d0353e17b2bd60b5ff1cddd5b70fc5651d0bb957f6fafc512a07894cd0e699d561d91b6d6c9704a9963a00cb60c549b2b4a77aa9a0e0016e0836cb23fccb06a686e96a3ea66540abb7a86f501daa2fb1eb88277b12745ec1c68713e5883ce4f11a4277d6db2ec36ddc90c525b872dd14a0af8e7d0185ec387a53f0e54c58aaf73d62b11a8fd4c7848da4e1edd52c7da08a3c1b185b9f73ee5c026e42621f84b50707cdd397b920f2b6648a03f72a04ea9e8afa09105b5d4101e8155dbf37639281680000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 12 170 x5
    0x044de045f6046d2045b0045b004524046780447a0457e0462804452045ba0442a0454c0436c043e40451a043c6043080443e043e40447a0436204542043da044340424004330043bc04376042040435804470042e0043760436c04286043940438a043300433a0422c042900433a042720409c042180424a0424a04178042b8041dc041d2042540415a04268040a603ff2042040413c0407e041280416403fde0419603fac03fd403f66040b0040a604100040e203f8403fe803e580404c0400603fca03fb60401a0402403fac03fac03ed00402e03fc003f1603f5203e8003ed003dc203e9e03f2003e9e03e4403e1203ee403e2603e1c03e1c03e2603dd603e8003e1203e9403e9403e3a03c4603dae03dd603d5403c8203d3603c9603c7803d2203cdc03ba603db803c1403cc803ca003a5203c1e03cfa03d1803bba03c3c03c6e03d0403cf003b7e03b0603b6003a9803a4803ba603b6a03b5603af203ab603a1603b1003a5c03a0c038fe03a2a039e403a34038b803a98039bc038cc03a1603a7a03958039ee039f8039a8038400390803a6603a160383603872039ee038ea038f40387c037dc
    x6 7022 ?_ ?_
  · decide +kernel
  let x7 : ℕ :=
    x6 * 0xa4478cfb263fc4aa791bdbda7376909d42e2ad2a5a5c4cc60138656a77e23788c2c743f6d514dcd5ebe57238e884149e04a788ec48afabdd3dd378052d47c8a4e876522fda83ae9a9eef7fe8f3020e0af512dc5b352a85b03b054bc1a92f30cac826e918edaf09dd65ff321370e0ce61f697cdaab4dde8654bd922cb75961e4a3da3da18e24980722f4bf5f4a0adef4d94b88d82d64644aa987a0d502b66c12ab7f27f06460d075eef418b9d0008e42517ad3c4452069411d7e4b1452cd02b5561dbb58c02fb50f7d5a1144a6cf591a87ee3eaaba6347ce7a905cc32d4f6bc31c17acea597124e95d259029f73b144e57af7467d3e8b5c95b1466cf6a7b55739b772dd70c1bc4889e5a000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 13 170 x6
    0x05352052e40538e0538e053520528a05226051860538405366052da0533e05276050d2050b40514a0537a052260505a04f6a0505a051fe0506405212051d6051fe051e0051f40503c0509605032050b40528a0510404fe2050be04f7e0515e04f8805014051400505004fa604ede04e98050c8050e60507804eb604fb004f7404f4c04f1a04ed404e9804ec004efc04e1604f0604de404e1604e7004dda04df804da804e0204d6204d9404d3004dee04cd604e5c04d9404e3404dd004c7c04eca04c2c04d1204d4404c0404be604c5404c3604c8604bb404ccc04baa04b5a04baa04ae204ae204c2c04ace04b8c04d5804db204bdc04c7204b0a04b3c04bb404aec04bb404a4204b32049ac049f204920049e8049f204b5a049ca04aa6049a204ace0497a048bc04a8804984049f2047fe0483004902049d4049200483a0498404a88049980493e04844048da04812048e40492a0481c04772047d6048b2047ae0492a0488a048440489e0484e047400488a049020470e046a00466e047a40494804632046aa0483a0463c0470e045e204718046780459204650047360463c0457e045d80460a045b0
    x7 6852 ?_ ?_
  · decide +kernel
  let x8 : ℕ :=
    x7 * 0xa2dbb77ed72166b5ac436a5f4b2537bb45b4f9df428ad13d4105f46013346d46b8a3c61dd67b3ce7d95cc5d9900647f096fcfedd217f275425484196cbd5d5e1557cb39d9691e15e308c457453d5a04ca9c3545cacf2d9ef1ddd41b369fe4ebf3ede962bdb0d5ec9f047a7de134a04f01ea24afc9b73cbf5f20be265049179c6ba40da5e05ff8378da64996621cfd0bd6e9e91ac2f9b325ca916ad245f28bdc0ce0addc10a51e8685ec94f22d51efb4e1ad1bf236f6a8218968cb3d406f8024b472b74e5bcd067280bda55393da906094780846663acfe3bb51d82a4ee697e517308585be0ce9e439da535dd7440246dbdfdbda352c2571be3945ef532eaca8f6d6865392420690c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 13 170 x7
    0x060a40605405f8c061760607c05ffa0613a06090061580611c0616205f3c05f6405f0005f000601805f8205f6e05fb405f3c05f5005f5a05df205f8205fc805fb40600e05eec05e3805e2e05f6e05fbe05e2e05da205e4c05e9205e3805dc005d6605d2a05d3e05e7e05ece05d5205cbc05d0c05c3a05b5e05ed805ec405d1605e2e05b7205c1205ce405bc205cf805ad205c2605c3a05afa05c5805c4e05b7c05cbc05c94059a605b5405b2c05b8605b2205a4605bb805c260591a05ac805b9005af0059ce05b9005a5a059a6059d805a280596a05ab405b04058fc058ac059ec059ec0594205a00059740591a0588e0591a058d405870058ac058a2057e4057760582a058ca058d405870058fc057bc05816058d4057a8057da0580c058de056cc0582a057bc0564005668056ea05604058520562c055fa05910056f4056400567c055fa054ec056680558c055b4055fa0564a056e005582055e605550056e0055500573005528055c8053d40541a0547e054e20560405410053e805456055be05442053fc05460053f2053c0053200533e051ea051fe0523a05406053ac0535205262053c00524e
    x8 6682 ?_ ?_
  · decide +kernel
  let x9 : ℕ :=
    x8 * 0x47499ae09904565a8f1db73395c4ab688d4fd43a592c446eec1c9e4a81fcec40ac39767ac33af2151067d5abb8631d1ccbd0f28e342d4d1adc4eca15c0c6f26e434306bcd8e4ad353fbe1a6064e69fbea72fa1fcdf97d8734bf87a2f65752f2d46973b20d5fe7deb10d3fb4647ca0d2a49ed8b47d49f62403e57da4252fc522fdbf36858b345ba77faf39c328631d7290854d76e8e3293898bc99968419894bbe4019b2bdc0ea4e67497e30f6a2c22da83c600b07dd4d7933a6178baedc4844fe9d32d1a44cab2ebebad0e53fd7c9d9b4fea74c1a23ea1e272c2f074f159dad461db5da11dac6beb56e60b9ef379052f981b385a657af570eb4d4b2b89a7f07bed8c41f5d986305b662cc550ae680000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 13 170 x8
    0x06e6e06f4006e3c06e8206dce06d9c06efa06eaa06da606dd806d4206dba06efa06d9c06c8406c8e06c8406d6006e8c06cde06e2806d0606dce06d1a06c9806c7006d5606c0206ce806ac206bda06c0c06d4206bb206b8006cfc06a4a06a1806be406ce806a8606c2006ad606a2c06ad606a2c06b440695006ae0069c806a0e06946069960693c069aa069be068c40693c069dc06a5e06a9006946069d2069d2068b006a540692806950068740689c06a5e068060677a0680606a0e0682e06ac2068f6067fc067d4068740661c0687e06824066c60678406856068a606658066ee0670c06748068420678406662067a2065ea0659006590064d2066c606748066ee06720066d0067d406734064be0654a0664e065cc0658606482064fa0647806554065a40645a0657c06432063f606536063d806590064460639c063d8064780643c063c406432064a0062d40648c0632406342063420627006270061d0062f2062f20647806482064500631006392063600616c06220062f20631a0634c062ac0637406252062e805fb4061580622005fd2061f80602c060900612606298060d606266060360609a
    x9 6512 ?_ ?_
  · decide +kernel
  let x10 : ℕ :=
    x9 * 0x19da258b5cf045adb989ac679ad3e155886ee4a967d34cde14f8f462245c702cb6ad0ac62092852e4dc3a6f9bb01e70e7f607b3cae351a49e568716bda12db8238970bcbca8c8d9711dbb3617294c042db067bd13a135a19dde3aaf55e16108a8a85dc2808a673f4389f258a117f7301dd3b296f615a6eb5645352b67d9894ecfe4d26d0d656dcfe8715f47b67f7029a0f18c653c7f0d73d57c40966e048f50f85704086756a289346643a0f1b1d50119e245aab9989836b9e63d57ff6cf6e1f197c31807036314ef5a0939ddcc7fc80b7a6c82375358eb69822b017241ed81c1e2a6abe150eccb1185061d3b3ba4ca02b2f2748f6642be22635e67815b66cad92c40cf02ff2ae0edea888f3eb1de74a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 13 170 x9
    0x07a6c07c4c07ae407c7407b5c07a5807cd807bac07ce207b5207bac07bde0793607b1607a4e07bf207a9e07ada07ada07ad007b0c0799a07a8007c420798607b3407b3e0799007bac079720795e0795407936079f4079ae07a4e076f207774078d207a58079720781e079040785a0797207a08078aa07800077a6076e807896078a00786e076c0076de0779c07738077ec076f20771a076c007508076ac07792077ec076d40780a076ca076c007800077d8078280767007742075e40762007620074ea07576075300749007652074f4074c20759e074cc07472074c20753a074e00736e0759e075f8074b8073aa075e4073aa074f40745e072560720607472073dc073f00725607378073e607404073b4071f207508072ba0723807396071f20731e072ce071d407364071de0731e072060715c0710207328071700733c0718e072380713e0736e0726a07102072c4072380721a071fc070da070d0070f80703a071f2071700709e072100709e0711606f7207120070d006f0e0712006edc06ffe06fe006ffe06fe0070d0070a806ebe070940710c06ffe0700806f220702606ec806f5e06ffe06e5a
    x10 6342 ?_ ?_
  · decide +kernel
  let x11 : ℕ :=
    x10 * 0x171a9f83083c43123f16be44657d3ad8843f9092422cdf19bb633d2d8ad39d1fc28f924412b13ebd36fe843676e7240b4b861a14002164e15a09e528a9f6734378e12a66040d3148c152875d1b41748fb22c39bf1ae9deba6f2fb2eca73919373b32a1995b0edc8fd678ae449557bddb81ae1f19478698979e83c7db38e863d46398baf2d307a27e6fd635f14562d65325deb9e892381023d2002b1d9587696542e995219157989a318f3f06aa0ca48583d07c0e0085304b4b2675809fffb2b77dea41b30b9940c1645e9229eeb075e95f68d2c10e5d165beb79e98d2ba698cd3c7f0a4b238bb00197bd61a92cb63d05a143841e983ffb24f584d7088a3a43cb74f902a8ff03457f9ee70c4cac6f99721cb431930000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 13 170 x10
    0x08c6e08a8e08a66088cc08be208ac00893a08a0c087c808a2008b5608b60088fe08aa208962088fe088c20898a088e0088c20888608778087dc0893a086ec08638088e0087b4087e6086d8088a4087780891c086d808836086c4085de088ea086ec0853e0881808750086740867e0876e086380859808778086420869c085b608656088360858e085480869c085fc085200857a085ca0864c084ee084ee0869c0841c08624085700864c0865608548083ae08408085c00866a0835e084f808548085e80847608444085f20834008368084260846c081e208232084a8084e4084800843008250081c4083c2081420810608174081ba082640839a08282082f008278082b40813808160080a2080ca0811a081b00819c08124080020814c0802a08052081420811a082a007fe407fee081100822807ecc07f6207ff807fb2080ac07f300808407f8a07e9a07fbc07fe407fbc0803e080a20807a07fee07ed607f7607f8a07de607ef4080ca07d3207fd007ee007e0e07e6807cf607e3607ddc07d4607d0a07bca07d8c07c2407d6e07d0a07d2807e5407d0007cba07d8207cf607b4807d2807cba07a30
    x11 6172 ?_ ?_
  · decide +kernel
  let x12 : ℕ :=
    x11 * 0x2e3c2846b45d32d182bf1349912de0143c7e2441875fa9460144f6caaca7d02162c59d997a14145f477b31da428f88f50ecf8532325a777e04629b91857f34c77095f2c6561ca1a808333cad2dacca5228b06f11e1bb36a61167627a5953a0981f9a6ace2852ac238084d84a7868320016dc4d465f2708dd1475be073a46536f1c6d6d95e91bdfed5f7ac98a094b277a3316064b38c33d68a9385d370624ccac92e0c1d192200c774324356ece1b5fb77e315d366bb2c47c32e2b0301d3f76a9b679b024ce1ddd50c9b559088c982ad63525663c43dbeb317d3e41d80c15cf8219dfb49296a950de6ac855a02a4cb9c6c801703635e8f6d6ddc0bf7b3e78be362530b4ca1934fdb52e33035877836e07aaf704ecd9a272736217a200000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 13 170 x11
    0x097a40989409786098260988a09a74096fa0960a098da095e209894099160975e098ee098c6096f0098f8095c40979a096f009920096dc097cc0959c09560097d6095d8097540970e0959c0965a095560956a095ba097a4095ec094fc094d4095240958809452096f0095060947a095ec096aa092ea095ce095e20954c092e0093a8094d409362093d00966e09448094020942009286094e80920e094ac09150091d20943e0947a092fe093a80902e09524093c609146091fa092cc092360918c092680922c0920e0924a0936209088090060922c0920409056092ea0907409114090ba0937608fe80915a08ffc08e4e091dc0910a08df4091500907e0914608ee408eda08eee0904c08f8408f7008ea808e0808fe808eee0900608fa208fac08ffc090d808f5c08ea80903808f5c08d2208e6208f2008e4408e2608f8408ebc08e4408e9e08e3008db808c3208d9008cd208cdc08d2208ce608c4608d2208eb208caa08c3c08cd208c1e08bc408c9608cd208afc08c2808c7808c1408c6e08c9608dea08ac008c8c0899408c4608b2408caa08a9808af208a7a0898a08b600899408db808b1a08a70
    x12 6002 ?_ ?_
  · decide +kernel
  let x13 : ℕ :=
    x12 * 0x181ce4750328ea631f79c939826c0bae809cf05f01fc44b4507995d09aa88bfc8ef916049dc268d3871c4dce25d3856cc98a921ba17a299c0f985d7cd28e132bc91595f34d40181488b9d1039c31a721b8fe317f8f76b8e5a434725f2b62a04c00c08535794fafc9bb7f1e44fa1ccac48b6b6756d2d38d3168aecc425543276de61e09a2e517bcd22e731494bdaf38ab06a5868c0aa87cc316da5e4f34deb4cade77be068c71dd9a5c6a246595c626f382f1b3900dd0a4bef6950fa8ff110181903a8bb00fa43966e6f69511686512d89f93f37deb81fa0b831dd9572e75195fa51d5c88ddd71a6e7418ca5c34319fe785491cb6d1011ad14e3568f643d63e03f0a4d9d5d1940e494d96fda626860a53390106f6642107f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 14 170 x12
    0x0a9240a7d00a7300a85c0a7e40a5960a7940a6360a5a00a7760a5500a6cc0a5960a5500a5f00a4ec0a4c40a6860a6360a5000a5320a6f40a6900a4560a5be0a5d20a47e0a41a0a5320a3ca0a1220a6180a37a0a4560a4ce0a56e0a51e0a3fc0a3980a3200a3480a4ba0a5780a1cc0a44c0a1ea0a2a80a2620a38e0a3160a32a0a0f00a0d20a3d40a1400a1b80a1b80a35c0a0000a15e0a0b40a33e0a2800a2260a23a0a1860a14a0a4ba0a23a0a38e0a0000a1180a2080a29e09fa60a23009fb009fa609f380a0e609f2e0a08c09fa60a09609ef20a01e0a01e0a16809f380a02809f100a00a09f4c09dda09ec009ff60a06409e8409f5609c9a0a11809e660a0e609cf409f4209d9409d2609dbc09ec009d6209e0c09c0409d4e09ca409d7609d9e09d3009e7009e6609ca409cb80a0be09cf409df809c9a09bb409ba009a1a09bc809a8809ba009bd209ca4099ca09d8a09bd209ac4099fc09ce009a1a09aba09a2e09cb809cd609a2409aba0991609bd209b6e09ba00988009b5a098bc0983a09c3609ac409a4c097fe09a60098da0990209a2e0984e09a06099ca099b6099700990c098bc098d0
    x13 5832 ?_ ?_
  · decide +kernel
  let x14 : ℕ :=
    x13 * 0x396fffd0c007537fb820581503d339908ec1e404d996f07d6db902914ef29de07ca09c6d7487816de83264c714b09d8966e2cd494a98526ae40691c6613defb3d141769cf69a5814dab29a74d445ae78e05091773577c47f61710789cc1fb08f7e0d431ced83231bed152f65a1f82002d65f2d7ea4264c3d25d5ffbd7e6c6f27394ac0d212bae6dfca0dc74e48d0f286399ee125cfacaba65929a0c9d37cc00f1cd3f70d82606cf0e4bee7a164602153ea3a1aef5a396f37fa8f5600040cd5b9a374c5b9e26836b585b4cc54cfcc948d174ec47befe8bd63270ba50f30077a09c1c71673a4224d23f45d9ef031f535fd83911c5fb1c58df20df820373d25ad7764a5c9a4f74494ca0fd003c9122084b359c9d830072a96cf5c54ccff778c9100000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 14 170 x13
    0x0b5720b6800b3d80b5d60b4500b5220b3920b2ac0b5a40b50e0b6ee0b5e00b4fa0b1bc0b4280b27a0b4fa0b37e0b52c0b4d20b36a0b4820b4140b1620b2520b1300b40a0b1f80b1bc0b1760b3060b2a20b3740b11c0b3f60b2340b4280b1b20b2340b45a0b27a0b2c00b14e0af820b2700b27a0b0ae0afdc0b16c0b0e00b2200b0ae0b27a0b25c0b25c0b0540b22a0b1260b0680b2980b0720b1a80b0fe0af6e0b1bc0b0f40af820af0a0af820af5a0ae240af780aeb00b1620b0e00af8c0af280af320afc80ad2a0aee20aee20add40ad660af0a0ae4c0ad840ad8e0af640add40ac300ad2a0ae600afaa0acbc0ac3a0aeb00ad340adde0ab0e0ac3a0ac440ab5e0acee0aabe0ad840aba40ad020abf40ace40ad660ac580aa5a0ac8a0ad660ab2c0ab680af780acbc0ab680aaa00a9560abea0aae60aa460abb80abcc0a9b00a9d80ab720aa640aad20aadc0ac800a8200a8c00a9f60abb80ac620a8480aad20ab4a0a9420aa280a9ec0a88e0a8700abb80abfe0a9e20a9740aa280a96a0aaaa0aaaa0a7c60a7c60a9240a8ca0a7940a7260a6d60a5f00a85c0a6b80a6d60a7c60a79e0a78a0a816
    x14 5662 ?_ ?_
  · decide +kernel
  let x15 : ℕ :=
    x14 * 0x2e33473c354f6c188d2a686c0eeb53c4b3f9e163433c7299c51ad92541a99f2ef42c122249d20ef3712c5b846fdc20e933934e071fc7bb135ac1b605e2ab42fcdcb164ce91b4d48fa1fa35d53b5af47e517d50f43accd6054b607a8c11dbfa566f697c3d7189eea6ad82ef241688c277364d2edd0714a4c813e9cedc354b6c530c987e5b72d907141397b199dc0042d5051c496b121b63841eed947c96a5151a9a826720e06128e7984117b9dae8e7753b435bba44431ebf42a940348c56a69602a5925007a3e5c4d2d154b7c171e8af5c0c3573c4c15076022246f149cd886be0ec5da55053ea8b7e4fb49e4ee0ae274195c3801982f7468692eafe570185733fc8fdffc5868cc6620bfb030fa8096bde5d4d143abb010c2b35a590499b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 14 170 x14
    0x0c3be0c5260c5300c4860c5080c3140c3780c51c0c4c20c2560c45e0c38c0c3dc0c3960c42c0c24c0c2c40c0940c35a0c1ac0c1980c3fa0c24c0bffe0c1700c2ba0c3d20c0e40c15c0bf400c3be0c1200c0d00c0f80c3000c1340c03a0c26a0c18e0c1fc0bfb80c1e80c21a0c0d00c1840c2100c15c0bf220c2060c0d00bf680c04e0befa0bf040be640bf4a0bcac0c06c0c0b20c03a0bfae0bf860c09e0bed20bd2e0c0300be6e0bfc20bc840bb580bc160be500bf0e0be500bec80bee60be0a0bd4c0be500bc980bd600bcca0c0800bc200bda60bcca0bd1a0be5a0baa40bc700bd7e0bf7c0be000bd920bb620bcde0bb6c0bb1c0ba040bad60bab80bbf80ba5e0bb440bb580bc020b9be0b90a0bb580bb8a0b9820ba0e0ba9a0b8920bafe0ba040bbbc0ba7c0ba400ba860bacc0b86a0b98c0ba400b8b00b9140baae0b93c0ba220b7de0ba720b9b40b98c0b86a0b98c0b91e0b9820b8ba0b69e0b8ec0b95a0b8b00b87e0b93c0b7c00b6940b6bc0b5680b4dc0b8a60b6760b7de0b8e20b6760b6a80b4be0b7200b5e00b5a40b6120b6440b7340b5400b6760b6800b40a0b7520b6620b5a40b4fa
    x15 5492 ?_ ?_
  · decide +kernel
  let x16 : ℕ :=
    x15 * 0xfee48b65206a82959144077c5ea52f497843fa18b5ff76afff387fdeadb6fb2fce7b014e426d4dfc867bcdb74ae404d9935e9f457ca692c512bd3598a7f0b891f164c392e3aa9abfe9c71c4fd1ee039c93bdcc9cd58bdb3a2d1a4680e5d63c63026bf418bef44fe4620f5818fdb658b6cf8821d6d7503029e636a3a9fb6dd8cbc2ad712dd7196ead9b283cfa310ea90cf6fb800b61738ff4cfa3292353471abe2a17eec7ee9b03cd79b638e6ba741656eb3589d739abfc171f228482116305fb49dedc09ea2932174b2786f445f9e444bc6b005a39cc4013d9e0188038379b1a9bed84e6ea71dab2b6f99ce2914a89d9550c0dadba299de0cd5955b59b6d3806c7596de1c7cbfa704064e9477da471e75475d35697022258ecd466b4697c4c8917d48f1d0000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 14 170 x15
    0x0d2d20d39a0d3680d19c0d3ea0d2820d28c0d3ea0d2640d2fa0cfe40d2820d1380cee00d1380d1ba0d2c80d0ca0ce540d1880d1560d4440ceae0d0980d0200d2640d34a0d1380d0d40cf120d0ac0d0340d1240ce9a0cf760ce7c0cdbe0cfe40ce5e0cf4e0cddc0ce9a0ce540cdd20cea40ce680d1560cfee0d1b00cf8a0d05c0cecc0cf620cdaa0ce2c0cada0ce0e0cd460cdf00ce680cd1e0cc240ce4a0cd0a0cf8a0cc920ce5e0ce2c0ce5e0cd960cc920cd640ce540cbb60cac60cb5c0ccf60ced60cdd20cd500ce040ccf60cbfc0cd780cd140cb980caf80ccce0ca4e0cbac0c86e0cad00cbb60c9720ccf60cbc00caee0ca4e0cd140c95e0caf80c9fe0cab20c9860cb340caee0c8d20ca260ccd80c79c0c9220c88c0ca4e0c72e0cb660c8e60cbc00ca800c8dc0c8e60cb2a0c8320c83c0c9220c6de0ca260c77e0c8960c5b20c8fa0c7b00c9cc0ca3a0c6700c6200c8000c8820c8780c4c20c6020c72e0c5e40c4f40c7920c6c00c42c0c59e0c56c0c5d00c7060c6340c80a0c6ac0c4900c6980c79c0c5800c44a0c3be0c4e00c68e0c44a0c65c0c6840c6e80c4220c3e60c3640c3640c51c
    x16 5322 ?_ ?_
  · decide +kernel
  let x17 : ℕ :=
    x16 * 0x2249293e661ff6180c6d5ffde0d35d4a3f8663681b90a111fde5fb5cc075cdeda996e176b5c537010a0d92e9137239829937b124d47ad3cb29e1fd1f2d266f325ad885e549ac6198bcb3bfdc9d9cec3db045d915f8d10ad1351354632b7074c0969d2360c66b64d8470fd08c9e5b98d91864d0e0e8d74129a13819af0a09a0d55828166c9cb4c3ba2a3cd2ff03941e8c02569521496f5f9dfa7c01b32335d4c56863ce66b3e1ce6c60005e4d0578baf743060b3b3f066ffc390df70960c828af97b77b1babb569b1d36df48dec655604dde8a892cfd460c970993f1f34b09987e1b302cd87d6afc4a575b38f4aebdeb13a556d616cf6099aa09b0a70a0a10ed4d1fb3fb359075af29dca7d70d4e151bfc8b4f2ee0dc56504c09f66b35e769e2b51b1e31183c68bc00000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 14 170 x16
    0x0e0f60e10a0e1460e2860e2ae0dfac0e1500e02e0e1460e1500e0e20e2680e2c20dfde0e09c0e07e0e2cc0df160df020dfde0dee40df160e02e0df8e0e01a0de300df980e0060dbe20de300dc640dd720e0420e0740df480e0ba0dd4a0df840e0240df660e0420dfd40de760df160dd2c0dd900dea80db740dbec0dc1e0dc780db9c0dcd20dade0ddae0ddfe0dc780dd900dc820dd4a0dbb00dd040dbec0de1c0dcb40dd720da340dcbe0d9620da020daac0da7a0dc1e0dc0a0dd2c0db7e0d8720d93a0d9b20daac0db100dd2c0db240db060dade0db600d89a0db100da480d9580d96c0d9ee0daca0da160d8540d9760d7f00d96c0dcbe0da2a0d89a0dade0d9760d7fa0d9300d96c0d55c0d8ae0d70a0dad40d87c0d8ea0da480d91c0d7000d6e20d6b00db100d5c00d7820d8a40d5200d85e0d66a0d5a20d8040d64c0d6380d5840d7460d66a0d5a20d75a0d7780d48a0d6920d8540d4e40d5480d6f60d7140d1f60d3d60d6ba0d5c00d5ac0d5020d5660d6ce0d4120d5980d3680d3b80d3b80d5c00d5020d6060d7000d5020d41c0d4da0d4da0d48a0d5b60d2be0d4e40d44e0d2e60d4300d386
    x17 5152 ?_ ?_
  · decide +kernel
  let x18 : ℕ :=
    x17 * 0x243521b9628fbf67e95246b1b164afed0dccbb6a2b6d0ab7d1541d00128262d0f7a15f835ce60ef066d2c04c740649e361162717ca0bce2fe44ad946c6779129b2104fcedd6ebf0ce09b7c3d71148e4475fe6cfc658171a4869a7003636e81cf30e659bb0a6821561a862b34f59c71cc30c0065fd2aea296f95c24955346798746f10fb7f9fb0744d78283ac98f28e6467941c4b03ae4c92aae5c0d91a2716d6588c74954981094531f54b582c514689ccd926c4b785248a7fc792e00c42fbf00146e5e2a1c1251873a965acd6014c8347b6cebbb093f14ba80eb8396044f07ec79144dcfc114494ffdb096863ac54cc65ff0d7be705d3f4c2ea163c4da704fcae41d183b7b2c4f656b81a4befcccfbadb071f23d1302d02e3fbae8afdae68f4d3e2eb00f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 14 170 x17
    0x0f0aa0f1720f0780f0fa0f32a0f0dc0ef920f0a00f06e0edbc0ef1a0f0460f1860f0aa0eef20f1860ee480eda80efba0eff60ef9c0eb6e0f01e0ed800ef6a0eef20ef380ec5e0efd80ee480ef880ef600efb00ede40f0000ed6c0ebc80ed3a0ebd20ed760ef2e0ed940ecea0ec4a0ebfa0eec00ebe60ee200ecd60eb960ebfa0ecae0ee840ecfe0eb500eca40eab00ec5e0ed8a0eb8c0ed8a0ebb40e9f20eb780ea600ea100ecf40ea060ea6a0eb500e9020eca40ed120ed300eaec0e8620ea740eb640ea560ec0e0e9660e8120e8580eba00e9a20e9480ea380ea9c0e74a0e8bc0e8da0e7cc0ea600e56a0e9340e6280e7f40e7680e7fe0e51a0e7f40e7180e57e0e77c0e5ba0e6820e8bc0e7ea0e7b80e4520e8080e74a0e83a0e7cc0e5b00e61e0e6b40e7540e65a0e7540e7720e4340e4c00e3940e60a0e6960e48e0e5a60e5ce0e2cc0e5740e4520e42a0e4660e4200e6c80e5560e4200e4fc0e3760e3580e43e0e2e00e2720e4480e4f20e4700e34e0e2c20e1960e3300e5100e4f20df2a0e2c20e1640e4980e3800e2fe0e3e40e2a40e1780e3120e0ec0e2180e0b00e2c20e2040e1c80e31c
    x18 4982 ?_ ?_
  · decide +kernel
  let x19 : ℕ :=
    x18 * 0x124f0876baf085bbc335c729cf0d9b2d5f81c9af15947c628fec266561facb7944818c7fcd90d5ac3e8edf52798d214559c5ccd6d46a4ec947edb0abffc3ef66fe84ed30a589bb6a457b6f823ca52fc99a5a619f98d62ae19444b299ad301d6d30982aacf99918f72450076314512ced608c31e9e63d62c770798fcd9ef40f1a76c50a3f66e5279aaa85953bbc211fdf73b448acdbac24c0c5eb661d02239e8cb0283a726ff5d7d8a561a20389f4d9396f4509d78fecd256a5684a0bc354537cf13a7db3d2b767988a90f70a6b7d581a5e6b3e7e4919d0fe037cfc745c8be3dff3105ab1b33960a14bb04a03a282e1e9fd9949d36fdc2f9201eba1c35ae14066aec678335f1cad245f3a590eac21284f123f71c821321e1d604a18fdb3234adb0da711cc1721f84a59d250924000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 14 170 x18
    0x10162100b80fcee1000e0fe1a0fef60ff460fe4c0fe6a0fef60fd2a1009010126101f80fdc01019e0fd5c0feb00fcc60ff140fc4e0ff820fdc00fd980feec0fdc00fdfc0fc6c0fd3e0fcda0fd7a0fb360fc080fc260fdf20fbd60fc620fc260fd5c0fdde0fa640fa8c0f9ce0f83e0fa000fba40fc120fa5a0fa0a0fa0a0fadc0fa000fb860f9d80fc440f8b60f8160fafa0f8480fc440fab40f9a60f9240f8de0f87a0fa820fadc0f9f60fa1e0f9600fc260f7760f88e0f74e0f9740f9420f87a0fa6e0f7bc0f9ec0f6180f9920f88e0f76c0f9060f8480f5b40f7080f80c0f8b60f6c20f6c20f88e0f88e0f7b20f76c0f7b20f4380f83e0f74e0f64a0f58c0f5fa0f49c0f73a0f3fc0f5820f5320f94c0f5a00f4920f56e0f33e0f85c0f4240f4560f78a0f60e0f3ac0f6e00f32a0f5460f58c0f14a0f47e0f1cc0f5f00f7300f4c40f2940f3980f2e40f2620f35c0f2a80f0d20f2f80f24e0f3f20f3200f0aa0f3a20f46a0f4100f4a60f5960f15e0f3840f19a0f3ca0f1360f0820f3480f41a0f2bc0f3a20f0d20f2440f0be0f3d40f12c0f2620f2800f1180ef240f29e0f00a0f1ae0f1fe0ef60
    x19 4812 ?_ ?_
  · decide +kernel
  let x20 : ℕ :=
    x19 * 0x7b919ee91145a3ee58debbfeeddb52b069a11cc6c1a6756f975eab27dd688c2791e82af8244cdf0767eac9bf239fc30b13558fd2dbd8b4151d53ef9583f9fc8dd8d47e42e8ac0e953104ffd5ba118531379b0a792a0b54f3c240d36ec60f449bdf0d1cdf9fac2e90ea6d87b6569153abf1b0f3d85210138f6b5510f66a6fd77b57ee8e7a497ac540274f7026b557143fbdd5aed951f8f0f3fddb283b541789171cb48bda0ff5a68446dd86d322b22487be1242c4affa5160d6b77d474268012b7e6a8d3b17b4ae3b0084c43fc25ddfc7776bd9f3f7e173accc020082af2e9cd288866deca1d02728270b4a702229d4552351117231172e5e0dd5c49066798c3805277caba55576f9593fdde1944d7e45338630f9f9f6ae1d9ab4da9d6cf72f26cd3bc5b1c822e3b53fb44b000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 14 170 x19
    0x10fd610df610d56110301102610cde10e28110c610e1e10e2810cd410c8e10bda10eaa10a7c10eaa10e4610cde10f2210df610c5c10d2410be410e501098210cac10d7410cb610b2610a9a10c5c10ab810ca210a8610c1610e0a10c8410a0e10c0210c8410c2a10b6210b9410af410a6810bb210a7210a54109f01084c109aa10c70108e210a7c10932107de10a7c1083810bc610a7c109641099610a221098c10ac21077010a5e107c0107521086a10806108381069e10a6810874106da1080610496107c01075210a54108e21073410914103ec1089c108601069e105ae108601073e1068a1080610766103561058610932107a210748105e0103b0106441052c105ae105fe1061c10680106801036a10342105221059a106ee107ac10482104781057c10496102e8104d21055e104281052c1052c104c8103c4104f010680103ba102d410356102661037e103381036a105a41046410130102480ff5a105fe103e2101e4103561022a1019e102981009a0fe2e1038810270103600ff00103b00ff5a0ff3c100ae10310100e01013a101301016c0fea60ff320ffdc100181009a100c20feec0ff32
    x20 4642 ?_ ?_
  · decide +kernel
  let x21 : ℕ :=
    x20 * 0x16b3bff6418a790fbe09eec3d63a29eed3c51932d8d65f62cefe50d48d02dfe8931beadb0691dc058bbb0c6d25c17106cc4531508cb12c6a2e16ac2dea67d94a9ba2ef9b13290ac61379e675bd1ab1f38b11afd5305d5ed8d273e31a0730924c128d00611c274a130b2123e2e31cb68220915dbf8c3e4313f6e5e68d1e1597a8bb5f5918bbf3917ec22cf4d37acde10df434c91c185d044a62a62f46f38713ba357b1716cc0d740bd4ac03846ae1c90b26f2badbb0dc62ce7399ba930976aee3c81502afa491a9af256b1c43cdc99a98b473b8e39cb119c9191adbda6e4de654fcfd623b1cac7082fe0732adb131f940fc72768b5655017c2b095d5d474455b9a9768f2a9e0d604587898144f6f183aeeda211d521ab765a57e8b74b5744e6e39fda0e21bd64867a65aaa20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 14 170 x20
    0x11db411c3811e7211f7611c1a11ff81208e11d5a11b3411e4a11f2611b4811b7011b2a11db411b5211b7a11b5211cba11cd811c2411abc11d0011e0411ada11ae411a8011c9c11bd4119e011ac611a7611a9411b3e11b9811bac1185011b5211b84119ea1168411b4811a441181e118fa11968119541198611c0611a1211c24115da1197c11abc11b2a1190e1171a117ec119fe116fc11ae4118c8119e0118f0117a61185a117ec11616119c21181411b02117e21165c1185a11968117b0115b2117601131e1142c119e0116f2115ee1192c11634117101131e1176011904116fc11738113a0114a41176011418114ae11468113f0117241131e114cc116ac114b8114c21179c114c2114ae115c61133c11472113641159411224113961130a1163e1151c1176a1136411454112101138211184112421135a1101210f1811170112601121a112ce1133c1129c1127e112ec111701122e10fe010c9811148111701115c111e8110e4112ba110a8112101112a1130a10f4a10fc2111161122410e3c112ce1101c10fd610e1e10e6e10ef010f0e10f4010ffe10e281103a10dec10d8810ec810ed210e46
    x21 4472 ?_ ?_
  · decide +kernel
  let x22 : ℕ :=
    x21 * 0x2e44ca7c01e7704234bb0199eba4424903a61ded9b2962ed7503735ca09b29017667cb0b43e234a0a5d4014f94150e54ccbdfcce4821e42c635479b7bc58f6a562d097677cba91ea2d0733d46d3d406d1e4962cb2e48d50a784155e3f3cecc4bc8f9ca7fa61c122021e9db8151372f1a619578c551f02ac69084f183baf4e2a0d24533acef33077175e30dec0827c9567a842fb81f30b8bf9af53757d44b18a0ebc0f3412e9055b3f492741f62882628481ab9d652e95e3eb17b9ce66b9ddc818a27211bd945c09c045a387289b7cfd7822f88c3521c17679a135ec2af0ab032226c4f536ef0291f80f566cc65bf7f7dc94305c2eda9d2cdeff6624c683a7f8c00de8f63d699538e085eb0af2761aab8a2bbca81cfdc507980c10e3e864af541f4fe5a2c9b3d3ee2d12b5b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 14 170 x21
    0x12e9e12cc812c8212aca12bf612a5c12c4612b7412d9a12ade12bba12b2412c5012d1812d5412b2412a3412ad412c0012a5212ae8129801289012ade12c6412aa21297612a2a1296212cb41299e128a4129e412a2a128c2128ea1273c12a16128d612c9612b10129f812ac0129a8128a4129d01287212b1012890127501276e129a8128901293a1250c1262e125e8128ae129bc128721275a129f8124941278c126ce12624126e212b1a125c01269c1289a129121298a125c01249412700125d41243a12386126381244e1252a124d0126101249412714122d21261a124bc121c41269c124ee1253e123fe124bc125d41276e125de12570123e01252012548124da125e81240811e6812296121f6121ce1221e1234a12124121061235e12354123181223c12692122be122dc12188125021252011f8a125c012246121ec122dc1234a11f62122461212e1205c11f8011eb811d78120e811f941204812354120ac11f6c11f62120fc1234a11f941223c1226e121c4120f2120d411f1c120de11ff811fe412110121421219c11f9411f4411e5e11d9611e2c11f7611cc411e1811d8c121f611e5e11ff8
    x22 4302 ?_ ?_
  · decide +kernel
  let x23 : ℕ :=
    x22 * 0x3b5958be9c41660813d633a4a320f8470f74ca606a47fb8ead80a68532265ffff85b2944321321039cba29a376061c6484afef0af76e9c325c7748acb18f022712adc41160eeabe8e2dc5d77640667403af8e133003fdce44d0bcde86958081817cdd10dce9225f8567b1285c07b8b76eaeb658513690d28978b7f1092966666c65bd201c3015fd081372d624223559ebfd166925a325b3a5004a73a9b450ebb419333683d0b2271ee5097f12de218aadd4b6ea20b368918efb8a82c3ba3bdcbfa03f465945cbebff6475722395c2365945f89afadb886c20aad3fc652395c9536bc38a51bce2df52a5837796558050a03ad339e63ac88166befaf9bf5f7760b438679567abec067af440998266ac83202b46436d5611e75bd9a529ebc42437a953789dc31c4813eac992729e5a9bc36e00000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x22
    0x13d3a13dda13b0013bfa13bc813e0c13e0213b4613b5a13b5013bc813a9213c2c13a10139f213b8c13d3013bf013c9a139a2136461393413bb413af613790138bc139161393413bd21384413b82138da13984138a8139d4139341375e1395c139ac13a6013a7413754139e813790135c413a7e1384e1375e137a413894138e41381c136f01357413a881370e136dc137cc138b21379a1359c136001365a13812136be1351a136fa1363213632137221368213452137c21348e134ca135ec135f6135ce1361413556134f21363c1361e133f8136b4130ba133da13074132a413524132ae136321356a1318c132d6134ac13434134841343e12ffc135d8131a012e441347a131b4132ae134ac12ed0132e0134e813308132221315a1311e13218133b212e9e1300613164133ee130b01316e1336c12fa21330812f0c1322c131f012e3a130e21313212f5c1316e12fe8131461302412ebc1325412fb61315012e621310a12e80130ce12f201311e12d7212d0412f3412e7612bd81300612d0412e8a1302e12fc012d3612e4412ff21313212d361301a12e4412c1e12ebc12d4012ea812e0812aca12f52
    x23 4132 ?_ ?_
  · decide +kernel
  let x24 : ℕ :=
    x23 * 0x35b8459e08f333bc182cdaa98af73e692c1eb9f487b096776ae0410526ab609baa0217b647499ebd12faab5622d162bd3d787ca99541e4cb434941114529dcac7c2d4d6e8843aee5af7062dc432185eb43aedaf0db6b4379ebbb07b1eddf9cc36e3e6fc3096b744b7e4232cd231abc2b9b4e4d7b6d7f176ba7ebbb6746f35278b0ee5811a07f89dcaa0df980c13334217d3e3ce900035b1c151f5238f63fc35b16173b17b5c7d84eaccd17b8013a72b1b9e04ff3910bf748718f9eed239dede42327aa1a137f4f90eff176c2c76135b1f3fbdb843060e1b39588bb68394023aedd875b35761713808b7e33e05540fd58df74ed829f35cea8d891195e42f77e7b61bd54c83b4bd474bd6c01038998f85687b5e61cd5d0499918e2e4e3a647f1dbb0b88cfce526480650d1081ab45b3795123400000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x23
    0x1480c1490614bf414b4014b8614b3614d8e14a5a14b8614a4614ad214cb214a32149a614b8614ad2147a814a6414ad214da2149e21476c14af0148ac1474e14938149421483e14a461491a1474e1492e147b21476c14640146d61487a14762148ca14834146fe148de14b18148701449c1474414456146ea1442e145f01440614528145f0146cc148661463614636146c21465e146ea146fe147d0141b81456414870148e814848146cc14618141a41469014672147441450a14398145641421c1484814582143e8144d81446a14582142a8144ce14442143ac13fd8142621438e1450a142801438e144421435c142d01446a13fba1425813fba144ba1412c140dc140b41442e14294140b4143021429e1406e13fce13ede1437a141b81429e141ea13dd0143e813f061414013ff613f6013f10142bc140aa1401413f9213e7a1408c140aa142bc141d613fa614230141b813c7213c9013dda1437a13de413f381408c13e8414118140d21403c13fec1402813ca413fc414032140e613f5613d4413be613b2813dda13c9013f6013f1013af613cb813cd613da813d3013d1c13eac13c9013c9a13f88
    x24 3962 ?_ ?_
  · decide +kernel
  let x25 : ℕ :=
    x24 * 0x26256d18b153b16b34af748c154ae163de09d6950b9ebac1ed604817014a4efdd678573912389fce57d233a8a24874602885e638aa040f26fddc2d16e6bf6a06165066de1b04dab0522200e2433730aaa9f7d7b46193cfe3095c533e51e6f0f24aa332277ea131c2d215064d0a5cd851387bc8f734658a15047609c3cf704fa7e755de217b59dd4bd8a5f7a7321869a9624b276ed5b56f9ff83de7f0d934ce58f69a32f746adbabc3a6f4270e0935ea97b694c12b76fb256c910351066684b4ed323f945fac80a87157f30c385648aa12974fbb578f8ed98e8701f1dc943521b4be66a6132355e24d1138b7ce1aa1b3eea8832f9588cbbe63f9dbc70490da0106d1e2b8f351bb789aba9506025ea0bc99aad19b5cb3239259b875d53db0261789af5f21c5a20c515cdabac3b8fbf2f5b848000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x24
    0x15a2c15a721599615ae01591415a2c15ae0157c015a861599615bb215a7215982159fa15aae15a72158d8159c81594615b4e15a5e157c015ac21577a15b08158b0156ee158381574815ab815892154be158ba158a6159a01565815810156f815734158601554015982158ba1587e15860153a6158d8155a415ac2157ac153b01593c1572a1548c156a8154f01556815310158ec157481561c15612156261548215658156bc155221561c154f0155f4154501552c1568a1568a152021537e1524815388153ec15248154dc1515815298155ae152341540015572153d815554151ee152e8150d61577a15216151a81510815450151e415202152a215202153a6151b215374150a41509014fc8154be1523e150c21550e14faa14d1614f461505e1545a152341504a150721502c1527014f3c151d014fc814ffa150b814df2150f41514e14f1e14f0a14f82150b814dde14fb414da214df214fbe14aa01502214e6014c1c14e6a14df214fdc14eec14f1e14d7a14f9614ae614c2614c9e14b7c14d0c14f2814e8814e1a14ae614c6214bae14c8a14e9214c9e14ca814ce414d0c14ec414d7014cee14a3c
    x25 3792 ?_ ?_
  · decide +kernel
  let x26 : ℕ :=
    x25 * 0x1296b77d9bd24531ffc0ae4920c351e25d303ef6485a9b0a1e0e8635ed6fdc9be4299c59c6f160257104021616d10a0019cdbe0b469120d07eab758807df9fcae18daa6e5f6841b9b8b423124377516266d25476c2ef6bb008e917ef78d6a8b7d13046234717c07ce0d9c8642bbd8e39bf335c61d72b828ea329fb9ccaa696d544db30c368490c2eddd37731b44eaeeed7aa1bc55bbe673bda629ff3a9f35e5f91170c53fa83312f4e2dcb551f75bce3d5cd0bfaccd6196b18454631a691fc87637728c33702b319f1b2411557885d8b01c34c92b38d4911f19163f23aa6f20d304a303ced0de08652e26b4ef8c5415d1bf2d6e2ea640797bbdfc988bc0c54be4b3b278c6792be183fb3030e54ff72a174181eb1d2c892be17f2408ef11ac37a149d226dcfd7384da133199dae0ea177ed06c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x25
    0x16ae416b1616d6e16b3e1688c169f416b16169fe1692c16a4e169ae1699016b8e1679c16ad016986167f61676a169c216940168aa166de1686e167d8169541694a16b2a166d4166481690e16a081680a16620167ba164c2165f81653016580168b41676a16918166f21656c1695e167241668e1676a1671a16544164e01651c161f2165941621a167ba165bc16558167b01642c166d41641816332163281635a165a8163781665c163281697c163b4166841624c1649016594164d61614816512163f01671016490165bc1629c163c8166521638c16292163961610c162e21622416102160b2162741629216558163c81630a16206160d01621a161de15f5416062161c016008163781647c15fc216396160081622e1605815fe0161de1613e15e321644a1607615e461608015df615d9c160d015e001600815f3615f9a15efa15be415f40161661608015dba15c0215c9815ffe15fa415f2215f4015acc15ffe15e5a1602615eaa15ec815d2415d9215d7e15cd415e1e15b4415d6a15bbc15c0215cac15bf815d1a15e8c15e0a15a1815e64158f615bbc1598215a7c15bee15b9415f4a15c0215c16
    x26 3622 ?_ ?_
  · decide +kernel
  let x27 : ℕ :=
    x26 * 0x655cf4f6c15868136e51b1252ba1be8a58b914878abfa263d2e33f91946f5dcef9ffb9ff22db30eaddbc600e2a8d4e4429d407e8f5e175b755547ca5b5276e4156de033011058a57b690e34592013bddc95cb9ca7baa21b43a4b7f9878165bc64214c2d5f2d19b146e78edd29dd2d43904ba49b8d59be85b634eba1b5f533a72abd58b0dfc3a7aa8933d4428d615661032df072167ad238d333dd24db75830408d6f81cb07f30b7df39c969ad03bf3de4e385580bb05812bb296e51d0c65ad0338deef5055d76306d64ddb93799bf9bde7df025f11ec1d8a2d926f7d773d586418c26cb28e9abcc8f93d156e29c07f5a725b088c7528c402cae70fbabce9c098d96ed378d53864c5b6ee15e1c33aa4b416f32b39b9c4d4cd032cbb762214d7cca54ab3a300c48ea2cf3efe228c106c0e0f37d63f3a0ff894e000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x26
    0x17cd217a70177be17a6617ba6177b417b1a1797617a52179a817642179ee1771417be21776417b4c17bec177461782217854179da178cc177f017732177e61789a1772817ac0176ba176ce17804175e8176ec17a2a1771e17638175b61778c17818176ec175d41796217534173e01770a174761711a176241757a173ae174441766a1746c17516177aa1755c177e6174ee1741c17336171e2174d0174e4175ca1708e173f417750175a21716a17318177961739017566173c2171e217368174081730417048176061716a1730417386173c2173c2171ec17660175ac173181711016e22174621735e1716a171d816fda16ea4170de16fda17002170d4170d417174171241771e170e81749e1737c16e18172321734a17246170ac16e5e1711016ecc16f4e1712e16b8416f0816c6a1711016e9a16c4c16d9616f9416fbc16cb016dbe16dbe16eb816c74170c016d4616e9a170ca16b5216a9e16c4216ea416d6e16d0a16f6c16e9017138169a41695e16d6e16c4c16da016bfc16d6e16ed616c6016d1e16dc816e2c16af816a3a16b2a1692c16d2816a761687816c1a16b5216bf2167a616a6c16738
    x27 3452 ?_ ?_
  · decide +kernel
  let x28 : ℕ :=
    x27 * 0x18e8652aaab3478357333b7eed3a011a12ca2ba0667628c2ec7ba1f1dbccd8a4ba4b0cd80c2f06c9fa2bb7fd9cc36aa703e1700a8e5b9642286b0b310e9a72ecc6933b740a88b7b5b6bbfcc027b8769ce3ffb4ed6d5e6c38ffad4b1454b80e88f8aaa2e59094ba1f8bb432960eabd4e1536ab15e6e7f73690160ca14a32a98ccdfdcff7583971569ae4052fab1214de107e85553735e3d2f2e2ba1cad80d4d7bc00e96e9ec9cd62e5f6346b9cdac137f052abe5749dd47dc7205f7c0307542c017729a80d51c3d4014c6a7f3f8c655ba98779208de1991529011d1ed9089b251838c7461f8567f8119b74127635444d2161b654a29fe244538b45095bdc91244bc4ce8fbe35aa871222b9b26672767251f768fc39c15c80e3a1a67a0a2c0faa52a91283a48e40da99c83d67211af69d1375227c5faf27bb00000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x27
    0x1879a18a4c189de189341898e188a8188e418bf018772189e8187221868c18704189b6189981898e1881c1892018240186aa18812184981860a18902187c21868218722187ae186aa187681896618448183da187361856a18a101837618862186b41879018682186e61831218448184701875e183da184701852e184521816e184ca18420183a81848418448181001833a1841618682186d21831c18376184de1847018236184b618524182f41852e1828618506182a4182b81831218344183f81859c183da17fd4182cc184a21804c18650180b01829017d7c18178182cc184c0181a01825e182fe17f1618074180421824a180f6180e21817817f5217fde17f5217e58180ba1810017fb61801017e3a180c417f7a17d541803817d5417fac17ffc17dcc17e9e17d7217ed017e7617de017ee417ea817eb217ffc17af21801017d7c17e94182ae17f2a17ae817eee1794417a5c17fca17e2617c9617fde17e7617d3617d4017c0a17c3c17ab617af217c7817f3e17dae17b9217d9a17aca17a8417a6617cb417bce17c0a17bc417aca1782c179b217cf01791217f981791217cb417ab61791c17b24
    x28 3282 ?_ ?_
  · decide +kernel
  let x29 : ℕ :=
    x28 * 0x6017686eb78d987f42381b467d91daeb4b45fff228c3d1018d8611d1ff32ada65480735764e3c7b7577e4e3edaf92eccb5fc9ac50dadd1e1015f4d7a81d0869ad2bd7c23a1af724450af3a8714d2392aaa0b0d0fd2acb37829ed95b4e2a5bf82f413fcf2ae2b0a5e12af0020cb80406f5470f8710980112196d723d486debf39217719a712b69d62e3df766d1e9da9b158c2048df2e3a22fb349298a851dcf29bca2e6c4b0a5b834c56715848679bb0088170e02936e88c78e571bf19f6830024d12d2917b40a9b52ecc23d7c0228d85048741ddbceb93fd64ea0f46f674600cd6494b43853c1995a5f826a960c415cd2b5c085cc1fdc425830cb1862fdde4281f3349955df949905c1c901ff20904501c1696101530c1f4691d21bb212a0af49924362e98aeb823095d65f78eeaad2b6750e8ebbe3218fb700000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x28
    0x1996a1986619e6019b541978a19b7c19956198de19bea1956e1996a195fa198b6199d81982019762196b819aa0194e2197b219596196c2199061978a1988e1971c1966819686193201950a19adc1971c1976c195321956e197d0198ac196681910e198e8194ec197441971c196ea195001973a19618194ec1960e195d2195d219442193b6195d2197d019884195a019352192da19564192d0191f41978a192bc1958c195fa1948818f3818fc41933419474193fc194921914a190e6194101930c191f41943819406194741949219082191ea191ae194d81906e1931619104192081909619456192f818dc6192f8190641900a1939818fc41928a1917c18e8418fec18e161938418e981923a18de41903218ce019078191fe18dda190b418ea218e3418f1a18d1c18e1618f4218be618fce18dc618f0618dd018c7c18d8a18e3418b0018f4218cfe18d0818c7218a3818b6418baa18f2418d1218eca18d2618a1018e0218cae18dbc18ccc18d4418dda18b7818ede18ce01878618c5418bbe18b8218ba018c6818a60188d018cb81894818b96189de18c541884e18d121848e18902189a218a3818808
    x29 3112 ?_ ?_
  · decide +kernel
  let x30 : ℕ :=
    x29 * 0xdc59b303160125c826dfbfec96947f7b760dc10918850cd3879b9b0563c4e3fd8319ac6fdea1a26721354c40d0e713b7662b97ff19521799356ed80cd58046a00b550528b56ce965e0596772504fd73696768ac61938b9728ffec8817c026d4424b7cb17490ba32b2c35416b8a5b5b6c371bf2e828ac251a60132589e5f07ed28d6f46f42b0135b09efb7ebead7f095a1f2cea9bd79fee994191ec7b96d7d10ebcb8e1aaf4751913115a6d91b4ecb96b79de2420e37c2f74683c9a6ec1ae6404191d15d9aa96c1fc08a3079826aca7780ad5efc8a52ccb88a56499283954bfde17e9620b5f079b4ac366b9aeecaadc70741da25d90e7f03fd043d3b53aeb5f4bb125fdfb178f389f3d1060e213082eecd306a3aca39e0ce16462a9837cb6d49b7158e94996e9c77eb482fd9dd4913b8b53238d999ebb18338cb39b38000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x29
    0x1a8ec1a93c1a7481a64e1a8061ab081a9961a73e1aa401a6ee1a6941aa221a7701a57c1ac7a1a96e1a4281a8c41a73e1a59a1a7701a69e1a8381a5221a55e1a5cc1a9fa1a4321a6801a6761a52c1a4d21a8b01a37e1a5401a8741a70c1a5d61a5221a48c1a5cc1a4321a5b81a5361a5361a7ac1a5b81a4281a5041a3ce1a3561a6261a6941a46e1a2481a2161a4a01a2fc1a20c1a41e1a5861a2fc1a4641a2161a0221a32e1a5ea19f1e1a1941a2481a1ee1a1ee1a3101a1f81a25c19ef61a4461a27a1a1581a43c1a14e1a0ea1a5221a43219faa1a02c1a32419fd21a02219e9c19d341a0861a0c21a0a41a4be1a25c19d0219dde1a2b619f821a0c219fe619dde19f6e1a09a1a16219d3419e1019d1619f1419cbc19ef61a20c19f2819e6a19e5619eba19f1419ffa19e6a1a07c1a07c19b5419d3419f3c19d2a19dc019b4a19c9419e4c19c6c19a4619b7c19d2a19b9a19cee19bcc19b8619cb219ba419b5e19b2c199d819bf419de819d5219ad219d5219c3a198c019dfc199e219dde198201988e19b9019b9019c3019bd619e1a19b18196e0198f2199f61979e19960199b019ad21987a19c26
    x30 2942 ?_ ?_
  · decide +kernel
  let x31 : ℕ :=
    x30 * 0x1e837fba6004830cc2f637707e77f110cf9458430b5de5f590cfa1bca4258cd5866ab967d99467955a308de3ecd78f7af4fffada15112da5671dbd49c5b3b5351a5251c806fefd760a758b95957eb5b629d6fbef2a0a6d9f518480b982646aebc84603d30a99b7fb8cebfb3cc290cd9e629e2d5f37e914337d5d9a6679f08c1f1e38669a0576e49a9508a4535e11482d1910ac2e7613f43227992692b6791d18f990c63fab04d42a803a9096209b415fac0b5f7fb33d9bdd607cfa79b005cede7c94ddb3f08aa3540f75ab08074969104dc4177adb9b5687475a680c1f2b50455076efd1b5f8253b3bbf4a9bea797510cb0eae9b8a66c3ed5b8d37452581ab1cd204cb30821200d7ea01a81d318d632c4553fd340558a3beca21ca49c4623b1e3de3f0d5c9c912922a62a4f7fa913884369dedce8757552ef104b44da37700000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x30
    0x1b8281b62a1b8821bca61b7561b9901b6a21ba941b8001b56c1b8fa1b8961b8281b5ee1b62a1b6521b8c81b6ca1b67a1b7ba1b65c1b4041b6161b6661b1c01b76a1b60c1b3a01b7a61b60c1b2e21b9cc1b6841b72e1b51c1b7241b3641b6701b5761b6de1b4e01b9221b72e1b3aa1b33c1b1ca1b1fc1b7061b5581b2421b7421b6ca1b45e1b6de1b4f41b58a1b4b81b6d41b10c1b4681b1521b4901b3d21b10c1b4721b1de1af901b4221b2e21b2241b3141af0e1b3461b4181b12a1b3141aebe1b3321b24c1b09e1b08a1af7c1af9a1af041b0761aefa1b0581b1521b17a1acc01b0621affe1b0b21b4681b1661ae821afe01af861b1a21b2381af7c1ae961ac981ae1e1aefa1aebe1b3b41ae0a1ad9c1af861b1201ac8e1add81ad601b1b61b1841af221ad1a1af9a1ad1a1af681ad061abf81ac0c1ad561ad921ac521ae461ae821aa5e1acca1ac7a1ae821ad6a1ad101ae1e1abbc1ae1e1acc01ac7a1ac021a9781aaae1abda1ac341ab4e1ae141ad1a1aaf41aba81a9461ab621ab301ac3e1ac0c1a8561a9e61ab581ac021a95a1aba81a9f01aafe1a8c41a7ac1a7341a9961a9961aa9a1aa0e
    x31 2772 ?_ ?_
  · decide +kernel
  let x32 : ℕ :=
    x31 * 0x309739bbfba3f1a8c30b6f1e1be48db0cd62a260cafcdd509117cd7e17a6e407b7e3ea570c0d591b78567542f12ad807544c0e6bd47a989274360fc8128c14b93358c6071a4970800fc6d31b9f1692a2fc00cfa9a4e842f6cd9758dfba613b0a90d2d3711a1a6958283dee3c83c85860c0d510dc31c4816c6c85f96767e2b45c5e3e79b66039019bb4ba2fb2c6341487bfb0258c771bb00de26cced7e796faa844b21b093d25a6c49c28b082b63c540370bb6558adb3c0e06c78b32f838129933a05fc59ebe611ee0e535568af2d473776a837183d34f3c7d3b944b53cb5127187739438dada928eefb9e712b2ff09a7ceab5294dbd6893e9083d22ace7cec1c78dc9d159f731bdac6f3be40db65ff43e4365d9df7f6389f1f048d9399e7c6df3c898817f888518401c848dd06c1144dec85ff4ab95a13f6ccca94a3be000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x31
    0x1c85e1c5e81cc8c1ca021c94e1c6d81c8cc1c4801c6381ca161c8f41c7641c7b41c6ec1c9761c6921c64c1c7321c5981c8221c61a1c71e1c5201c5661c4261c5661c5c01c4581c73c1c8401c6921c82c1c3ae1c5ca1c1921c4e41c43a1c3cc1c5841c5de1c41c1c5201c5ac1c4301c64c1c5341c5161c5b61c17e1c3901c4441c1f61c2e61c5841c6061c3861c2fa1c44e1c23c1c3cc1c4301c0c01c25a1c1921c3a41c2461bf1c1bf581c3f41c1101c4a81c0021c0021c2821c1241bfe41c1741c25a1c46c1c34a1c0e81c1061bec21bc741bf121c0ca1c08e1c2001bff81c21e1c1e21c00c1c0c01c2821c0341c02a1c03e1c25a1bec21bef41c11a1c07a1c0b61c1741bf4e1c1741bdaa1bda01be361beea1bf9e1bdd21be861bb021be041c1e21bf761ba801beb81bd501bd5a1beea1b9681bde61bca61bbac1c0161bf941b8c81bb021bc7e1be4a1be9a1bbe81be181be9a1be181b9ea1ba121ba8a1ba6c1bd1e1bc061b8aa1bcba1ba121ba301b9a41bc6a1bb661b9ae1bb7a1b7881b7ba1baa81b85a1b9b81bb481b8f01ba121bc061b7e21b8aa1b9cc1b7881b6b61b7881b76a1b51c1b882
    x32 2602 ?_ ?_
  · decide +kernel
  let x33 : ℕ :=
    x32 * 0x452c174ff08cc57a4212acecc97bcb97e04fd58af167ec2761b800c933b0104b2f6fd667023c61a35f1625402ed62a3ce4e1f8425b26f57f3a93fa9efc5e51f0e8e9f0ee314a9d8e5cd9631115606dd124bcff94c5543251b90bf9418dd9e26f5462ee86da95c7be18cfbdb60ca5d42000e86657dcc3037061303b7adc2a615a89e4f356639da6bf56201701307dbb99c22d3c573fe8735601cfbea778800227b458981d9392c79bc30dd5ed897c875cc5d17704102f26618e3712801ed113f6bffa638b6d3daf6eb41c3e54207a6dcfc0751b67c64d8ec3915a5831eba42b6f5e4d48a1ce8405e6d650f6e87f65a624a053078cf7974a822212a9887d06df498ce16234a893aaf418a36777f43596bb1a6bb8aa39f9da25250d2d6b34c93603f6f4fe5da6105727467c410d031c63fe5496682394adc4fbb32200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x32
    0x1da741d81c1d7b81db281d7861d84e1d90c1da2e1d5741d56a1d8a81d9981d4de1d9a21d9161d6e61d7401d5d81d7901d6281d70e1d7ae1d1b41d51a1d42a1d51a1d3e41d5b01d70e1d3e41d56a1d8941d5381d59c1d2f41d5f61d6461d1821d3f81d4201d3581d7541d4f21d3bc1d7ea1d4481d5101d6641d27c1d4c01d57e1d2861d43e1d6be1d2041d2181d3f81d4981d3ee1d3b21d1b41d1d21d2ae1d4f21d4981d59c1d1641d0d81d1781d4ac1d0601cf701d0061d0f61d0e21d04c1d1501ce8a1d0881d2b81ceda1d11e1d0601ce1c1cdd61d0061ce1c1ce621d07e1d1961cfac1d01a1cfa21d0ce1d1c81d1fa1cf021d0601d24a1cf341cca01cd861d0421d0101cef81cdfe1cc641d2f41cdb81cc3c1cae81cd721cbe21d1281ccc81d06a1cffc1cf021ca161cf521ce8a1ce261c9e41ce441c9d01ce441cbec1cb881ca981cb381cc321ccd21c87c1c94e1cc281cac01c8cc1ca0c1c9621ccb41cade1cca01cdf41cc461cbc41c96c1c8d61cd401cbb01c9a81c98a1cb421c9ee1c9b21c9bc1cc8c1c9f81cc6e1c7b41cb061cac01ca981ca8e1c9d01c85e1cb421c7781cac01c4b21c7d2
    x33 2432 ?_ ?_
  · decide +kernel
  let x34 : ℕ :=
    x33 * 0x515730d497712722d2a94c9e8baf8cc457d5d42a559db9b0927139dc9c915c79899b400e9b4faeeeb20af573667e8d0121183fbc148c1be0e9b2520c9d9819791d61a08e15fb16b468725157ac1d8f31ec0522aa0ca8dc063ee6e8a6dc8e2824cd98421fd7ddf78301a2a695ee81da25854fe41992a2b7959fa0c810625305a7ed60d214cc3a416882690711bfe672a6c1bde741a4157734b02e438735cbe7026a3152577a61ee9152bf5b076dfab9f7fca04d680d9f9752dc063ecb3f54bd798e807f364af1b634b591206aef236457055a2f79834f85e16a337148a9b3819117cd1e340fc490335ec77abad06b8154045dda8f8edcccc4d65bb7bee269dd8d6d9b748ae95bdc51499bbcf38e9e9669b460858e5757d8f92668a932b77af36874a4b44b415bf4e7663a2ae68e35e7ac499c2b595344cad482d4e250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x33
    0x1e53c1eb541e4561e6cc1e6721e9b01e8481e8d41e5961e9741e6e01e9241e6541e5781e8481e8201e4381e5e61e6c21e44c1e9601e8661e5be1e4881e4d81e91a1e50a1e6681e4c41e67c1e47e1e9881e5e61e2801e6d61e2441e4741e49c1e5321e6041e4921e1681e5b41e4f61e5501e4f61e4921e2b21e6041e55a1e60e1e24e1e4d81e0141df6a1e1681e3161e2d01e1d61e2941e4ce1e6681e4c41e0821e1c21de3e1e4381e2581e5dc1e2f81e4a61deac1e1721e0b41df1a1dfba1e1c21e3341e1541de341ddda1e1f41deac1e30c1dfb01e0aa1e0a01dcd61dee81e0961dfc41de481de481de0c1e1e01def21dcd61ddee1e0a01dee81ded41e1d61e1c21e1541de661dbb41dc2c1da881e0141dce01dcfe1dfc41dd761dd441de3e1e05a1dce01de2a1dda81dd621dbbe1dcfe1deac1df421db821de7a1dd3a1d9161d8301dbc81de981dbe61dccc1db321df241d81c1d8801d8a81dc541d6461dcae1dfa61de3e1db001d7cc1d9481dd441dab01de201dd121daa61db781d9521d89e1d89e1d92a1dac41dc5e1d7901db281d93e1d8301dc4a1d7fe1d6641d84e1d8bc1d8121d9ca1d718
    x34 2262 ?_ ?_
  · decide +kernel
  let x35 : ℕ :=
    x34 * 0x5586a787d4b21da3af889adbde528193fd1a2f1eaf147ead0af4e623483880a2d9a1fd6f71b9cbcc059f1ca98d6d3d8bf6d09d68dfac2535c54ad01673e4f77adeb846527f64845effb7adc5e1ff1b6b147db4d843bab2891ab45688a55b893c8291588d71ada05ebf5586f9232e8f1b42d060c9aec03727e04b4622e33db0f36dcd99841fa835d525a3663f3abbbb0eaaae1229ee4446cec78b445f93146d7c07a117bc7028c2d0b1d74748df65624837d2d5e8191861ca4d7160fefa78f11ad74d136fd68cdd2f0a9dbef2573f68cf36b822ed18dca9c502e4f4d221417f06d88f043fcfac064a930fd74319fe1bb84a2d9fea663064c20c4eaba8bda9b69708d638f3e686bb54f7b3eba7dae5976f4ab24bba1c58dcbe64177b73ab4b566cdb7dbb4651a556e3c45eb5c3ad6ab2d38c0eff5c603b01678ef01c2200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x34
    0x1f6a81f8b01f6621fa7c1f68a1f6941f81a1f8a61f4781f87e1fa541f3ba1f96e1f8881f6301f75c1f45a1f5181f8601f63a1f70c1f89c1f6ee1f4c81f69e1f57c1f3101f8601f5a41f7ac1f43c1f48c1f4be1f31a1f68a1f6121f11c1f54a1f6081f6301f3241f4a01f4781f18a1f4dc1f28e1f2f21f07c1f3f61f1f81f61c1f1bc1f4c81f2ac1f2ca1efe61f3ce1f4141f4641f2e81f3c41f2841f0ea1f2161f0ae1f3ec1f3241f4501efdc1f1121f3101ef6e1f1e41f0c21f0c21ef281eec41ee4c1f31a1f2701f0cc1f1801f23e1f4141efaa1f6a81ecda1f4781efdc1f3561ef501f0181eef61ec121f0541f2841f18a1ee6a1f27a1ed0c1ee9c1f00e1ef501f0f41eafa1f1621ef321ec3a1f1bc1eeb01e9421ef3c1edde1e9ec1f18a1f07c1ed0c1ebd61ec941edca1eeb01ee101ec121ed0c1eff01eed81ee381edc01eb9a1ea501e8de1eb861ec441ebd61f00e1ece41ea141eec41ea781eb901eb401edde1eca81ea3c1e92e1e87a1eb901e8b61eece1e8c01eba41e8201e6ae1eafa1e8701e9421e87a1ec801eadc1e6a41e8021e8201eb221ebd61ea6e1e5d21e8b61e6181e8de1e672
    x35 2092 ?_ ?_
  · decide +kernel
  let x36 : ℕ :=
    x35 * 0x46d2c20909d1b0a52f4f3bd4fc17ddd54ba67fb869ae79447f6cc0afaa4dcfb44dbb5ac4cd4a0aa4c1db5b5133425e8f40176e10010c6483b738befbe8cf9218c6e440ff7ec15a4681b14b1acf2a7a5437f3106038ccf28f8c1022d939c01e4ce2f3138a077021dbcc5abf1325c46fa6ec71ab8b7289eb31a76994eeea56d56d41cf7aa1794c704cbb4692ae7988756f6c1a3b246834f29fdf3629b2189043039e85f39d5fd42c4ac8e8a5ae3a031317eb41240ba8069a5f310772ff1e8ae01f66593d16af6008d77e6e73165d4aa8cfe999983736e50cf16c19422b57f16fdf515421475337e313077f76f29019a74e60535abde5a98c9e82c32ce286e8d8fd26bc92feddbd8a72831e00752bd88a712294b8bcaba951a9ff216b1c8b65f71440816b24ebb8699ef4713724a915abb69a61afea7236f857337339bc088a76ed38000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x35
    0x2068e205b220922208f02070620a58205bc2062a20b3e205e42040e202ec207ce209402038c209362090e203b42042c205582047c2077e2061620990206de20904205262051c206b620738206982076a204c2205a820382207ce2025620576204c2204542058020562206d4204c2202882040e200b2204722074c202b020382201ac2029220242201482029c2051c1ff8620422203142021a202ce203dc203b41ff682022e20210202881fd602017020314200621ff5420468203be2003a1feaa1feaa1fdc420076203c8200da201de1ff361fe821ffea1fedc200a8201982012a200761fd601ffea1ff401fd742038c1fee61ffd61fe321fde21fe781fbc61fe82200581fdc41fe822001c1fd061fc701ff401fc7a1fe6e1ff181ff221fe501fc981fd101fdba1ffd62003a1ffc21feb41fedc1fc981fbbc1fc481fd9c1feb41ffb81ff181fd421f9461fcac1fd561fb1c1fa041f7e81fcac1fc8e1fc021f9dc1f9c81fa681faa41f69e1fafe1fd9c1ff721f7201fac21f86a1f8d81f8c41f8921f8a61f98c1f8421fb8a1fc3e1fb301fc481fa2c1fb9e1f70c1f4961f9321f8101f6761f8f61f5ea
    x36 1922 ?_ ?_
  · decide +kernel
  let x37 : ℕ :=
    x36 * 0x34f4e5412e53f4c379232425cf6799db5f21d57b03b639e3fa84dce53ea6b46fda3a1e5270f8dd5607a5ba9e3e347dc28a13aaee5bc8d8a3eb04b38055ab6584332cf7e5a3672906749c52ed5b22e338c3d6fdb39cc3a105f7eb2b963469b491b83b8a18b6e9ca271d632abebb14512ce4c286820f5005b186d86871f539e5590788688f01975a834f5ae118da45e9c10fa5df19fdf3e4ea37d65b6c6193de9c7cdc6ecae83beb34cda15eff08b5d75feca5394a5fd97eaf8eec2b154a30e8926043b9991fd1cae96f5e2ee4517b1e8a3375791424e24d8b4925f5eb9a8f1dff5e3746c69d04c242a8a644c3f05ba20577131bd4ea1110f2846bdea5fc13a2fff2de1247adf5fc8e006f0c9a1267104de82b0def065fc75b1310bec0ae72bf8657c9bb5f9e7388d2838c1c20e10d4ff6c8d4f44851e3ff74526eaedd1ad0e1e74000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x36
    0x217822182221c14217f0217782173c2162e218902178c21516216ba219b22173c21958218e0216f62155c217aa2164c216f62178c2185e214f82128c218362141c2128c21430217322149e2170021278215d42171e21264214302162e21390213e021372214a8212dc2155c21804214f8216d821610210ca21214211e221188215522102a214c6213c2213d62128c2123c21462211f6212e62114c217aa21368212a020f94210de212b421322210e82123221156213c220fc6210b620fb2212002132220e042132c2126e212dc2134020f6c213e0211a6213ae2104820daa20e04213b821282212b4213902123220f7620e8620c7e20fb220db420d5020c4c2119c20ef420c062100220d962100220ee020ed620f6c20e2220b98210b620c4220cba20be820e0e20d462092220bfc20e0420b8e20d502095420d8c20bac211ce2095e20efe20e362106620cb020b0c20904207d82081420fda20cba20b8e20cba20b8e20c1020b7020af8209cc20ab2209722092220706208e620aa82070620b5c207ec207ba20b2a20a8a2092c20954206482076a2085020940209542056c206a220ae4206f220b66
    x37 1752 ?_ ?_
  · decide +kernel
  let x38 : ℕ :=
    x37 * 0x21e82d5357d2105071a2025625886d172033a62d317b78bf2d28cc0c5058af1b5c6d2fffb94857530750d64c88d082f207f7383ce4c427cad6baf95afdb192513ca59522070b3557c039476df1bb792242f55f23e2eb4ecebaa05a8cbfcd2cae288cd6767db8b13c71522387fe60ec92481e98e0db62060815cca37cd7816909ab19457cc8c24ebd17aea83a1c51568d73e7f74873f4b06a00647d733509a99b4bf540511c69e69c457d46c54b944fdb53614773a5df509fd84fe1e8d7177cdf99e87a8c5e00b7226ec5f74a8eee6db2d5c98589c514e44805f0e89e2b4953839991e4a92a9d4a3e76161f37d8981669049bf2cd7fa31c5d9b639325c1a0fede5ea749628683be5e2868ebe852bad6996ed7a640cdea2024036fd651bd56f951587a4fad23e5a730813ab229ea524b3a767a22de7b9b89d3bd632f9ea2ee56af500000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x37
    0x22a2e229ac2286c2297a22844229ca226aa228da22bbe225e22246622510225d8225ec226dc22ae2227b8225d8226f022510228942257e22808224ca226962260a229b6225b022380224482242022646224ca2254c226f022a382239e225ba2240c22330226002240c22574224ac2233a2252e22768222f4222c222178229662210a2247a225a6223622256a2208822542226282234e224e822632221dc222f42262821f0222402223ee220a62235821e0821fde22510220ce2219621ee42204221f022212821ffc2222c21e76224e82233022100223082212821f2a21c7821cb4225f62204221b882206a21f4821e0821fe8220102201021f16220ec2213c21f4821d7c21ef821eee21d0e21e1c2225421f2021a0221bec21f5221bce220a621ea821b6a21f3421c462214621c6e21d0421cdc21f4821c1e215ac21a0c21b1021da421bc421a8421c5a219b221cfa21a2a21d2221a8e219a821f9821ae8218f42207e21c142193a21aac218f42192621ab62184a217e62177821b7e218c221ab62175a21b562171e2187221b2e21b9221a5c21a0c2199e21552216c42196c217b421c002151621746
    x38 1582 ?_ ?_
  · decide +kernel
  let x39 : ℕ :=
    x38 * 0x154771625ac40da457c1802f429e34bc3e50db7c137f622063c8afba3c091915cf3587f5694429e0c320c221bc87bf035262fba86878a10ad5700ec9bd029e692eac5f8f4b349b708f4cbd45f31a2a65b14b6043b0ab678ffacf98c023b64cacaca4b3200d730921d97223b7f4d38ed11bee8e0b3c67b6d19d546523910858458efaf4c40f06c6adaf8c204968ba928ed194f09bc4e416d8534206b6209b93c056fa67b418be6c562bab2fd4f5d01dc0365a2e184d250bb1def831e0f7bb6651b63104b74d4b6547a0c6d4404b3e6a21388e1797aebf7e6199b3bb718a7855e57631d69b1fb8c7cda233181df9b5963e5e805ac06bb5bdd7c2a11944661d5c85847b62a90cd42da7e91af43791e49f40b025a4d4dffe25c07e429aa167ab81ce65150bc71b9816e866ed84d5d31be977708b9b23fcbf9eb682616edd35f34dd4e6ab1810000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x38
    0x239242369023a82237f823c76236402377623550235642350023a1423686236d623a322396023690238482371223a96238342376c236d6232d02352823a642353223bc2236182356e2376c2349223762235822365423456231ae237bc232bc232e42356423546236b8237bc2369a232b223884236fe233b6233b6236cc2358c235d2234562341a2338e232bc2379e233ca23474234e2235962370823762231fe236042338e2333423168233a22335c237c62301e22fc4235002349c23186231d6230322333422d6c2326c2302822df822cb8232442311822c4a22fa622f56230d2230502308c23028230aa22dda22f56235fa233d42335222e7022f6a2301e231d622fba231ea22c0e22d6222fd82310422a6022c9a22f9222d9e22d1c22b3c22dee22e5c22f4c22d6c22b3222a0622e0c22e2022b3222cea22d9e22ea222d8a22dda22dd02283a2262822aec22b3222b5022cc222a5622dc622b6422d7622cea22d1222c2c22c182292a22d6222d6c22ad822e16229c022ac42292022b7822a10228d022b28226be2290c22ae2228c62281222920228942290c2286c22a2422bfa2262822cae22916
    x39 1412 ?_ ?_
  · decide +kernel
  let x40 : ℕ :=
    x39 * 0xa259389f535722b8b56fc645b3af040e76ba9922878797b8126a73aa343e2a1df86859ac437669de828334e4ed28d81897b429134af8d6185ab633128d0790d366b6a032c1101632c1ef12a1a9634d743d4956e4dc6e3ba82eef6ff8a85fc299faf12839e0cb3035533ffb3c8379d8ec611bd5f6fb3a96e122db6e94648b130c7eb644fa5feac54c0149632c0647efcc58114078aad3216a92025c371e00800b4ec9a42355f1209c56a8be2d4ee2d0133448c97601a2eb5367cd4a2cf2cd7cc507e217cc0c893ecb0e3e0001e31c2b51b55726e79e4934ce6c9f58b943f578997b826d2ba0477e224e37f6d08b65bf6c9d1e4b2ee39bd71f51cc05e0fb9f1ffe73ea89edd05ebdbc20a46ba113f3ee36598d99465e32954e67f9e41fb9d1e1f224202d41f05a80c429ce24cd80c546fb92db796511dc11d7acfab48db271510fffef80000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x39
    0x247982493c247e82496e240b824c6624aea248d8247a224608248d824b5824676245a42474824a54247ca2434c247c0249be24c982454a2472a248d82473e2475c2481a2455424766247ac246b2249e6244fa2475c241302478e2489c243ba2444624630245ea243f62452224284244142470c2472a24036243382448224626244b42477a244a02402c246c6242d424374244142436a2414424194244a02435624270245682400e23faa244142454a241da24504240722441423fdc23fdc241c6243ce245f42446423f1e23dde2439223ff023f3c2466c244b423d70241262405e23de8242fc2402c2416223e602428423f7823f78240b82417623f5023ea6240e023c8023cc62402223ed823ba423fc823dd423d6623d7a2413023e7423e242431a23d02240a423bc223c302423e23be02391023d5223b2c2393823bb82394223bea23b2223b5e23d8e23bfe23fdc23b9023d1623a3c23de823b9a23bfe2399c23abe2374423d3423cd023c9e23cf823c76238b62398823a6423b0423a7823b0e23d2a23b18238d42391023c7623aaa2396a23aaa23ad223b8623d7023b40238342396a239062394c
    x40 1242 ?_ ?_
  · decide +kernel
  let x41 : ℕ :=
    x40 * 0x40edd9d48d953791391099c32551ac28361080ff02c4eb6c8e8f3b738e36dce49eab77a50d3aad23434dc93bcd288260faf7351355871e19217715d9d7e445f1710c4854d8010aefd3bacabf7813326045ba514b441eb4c47f1900b21cca34964cdd0b98e7bb649d2a31e018ff7143f75c6a28656a0ba0e8ed3966b2e00848923c84e38d74538839d4966600f790e8729a9a74589498aea315cdca2b9f069d6169873a7cfab4c5a36613d1b3e5de896972d344ac46d9513b229085da3bebd042e8533f5e9de39fdd5c35ec88a3670ab604186db6e046f7199eb77f504c1398439b8911300810b03b8f365a43a49c005ed14eae5ea7ae6f0edca59787ea7b83677b2c210056760c4ee1b2b183974555522d8863a34792cc1225aa879a721e73fa40d1be81e5a47a527d7ef46f22664a38686deaa3a1dcdb31e6397bd2c85134bee323c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x40
    0x25954258e6253dc25904255ee258002586e25b70258c825422258c8255da2542c25a44259ea257e22560c2572e258642576a25c2e2577e258282549a25882256c0256fc259a42515225828251ca257ce2553a25620255622594a2531e257562567a25648253962540425698258f0255802563e2536e2529c2540425a6c250e425508255c6254f42553a25710253be24f22255da25314250d02568425288252e22508025332250a8253f0252ce250c62530a254542518e2515c2522e250da254682514825076252ec24e8c254a4253fa251fc250bc2519825166252102506c255da2517a24cde2530025030254e024ff4251162506c24e96251de2509424f9024b4424b6224f0e24b8a24d10250ee2506c251fc24c84247e8250a824d9224bda24f6824c16252e224dce24d1024a7224e1e24d9224d7e24ac224e4624ac224d7424edc24b762482e24f3624e1e2492824b7624b3a24ebe24d24249f024950249dc24dd8249d2249d224acc24c202494624c84249e62482424bc624a6824b8a248422495a249fa24c7024b1c24ae0249dc2493c2499624b3a2481a24a6824860249e624b58249a024a2c
    x41 1072 ?_ ?_
  · decide +kernel
  let x42 : ℕ :=
    x41 * 0x19fc1902f5f2b09dec853e7bc6649bce140964f7fdf50bab63e596a1337a3908b6f4de1b1f08e637c6b2183366b0e14e8bcbd98a6b22c0e7a35dd2b1ccc77c4bb8fe61297bd27737fe39db8220740303a6cfb3f5cccc0232fa4fa725694e19fda2492d419262d3e8a5fd94dcf0bbff75464374acfa2b74e2d64b2b86e7b0de6cb5de397ce8490cb266de56af8b87457618ca85937d2ac90af688e4424de67afcb15eca13b10c3f0d618efb30ac3182961e9e05467639108a027dcd7165497e4e9a6903e373a18b1fba4dbd1ba9244bdcceeb66dde639670531a81d9b5f25f38fb5524243495d968cab1ab75e6ab610f2485fcddda6ea777c1b9c515a472174b888016dbc1b9bc98b5f045034672e13e5f7e6414dc21cf0506dc74319522db0c9d2dc72088b4c1d3a3b524dc0d43968cf2520d2b589b41570cd649dda1bec27c0d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 15 170 x41
    0x26bc42655c269082682c269ee26ac0269c626cbe26660266562682226a522678c267e62689a26a66267e626994268c22675a2675a26476268682650c268e0266922667e2671e2662e2658e26872269582661026480266f62689a262462681826408263ea2606626624265de264b22649e2641c26610261422662e266f6265d42630e266382621e264bc263fe263ae26174265d426390260d4262322666a2647626322260ca26476263362626426106264a8266ec26124260c025f8025ec226408263fe260482644426034261602621e26160263e025d1e2633625f4e262322634025f58262002616a2619225e2c262142607025e9a25f6225fee262f025d9625e0e2603425d8225c24260842607a25ff82652025cb025cec25ea425de625d8225f8025dc8260ca25e4a25f3025b3425dfa25b3e25aee25c742592225d0025d0025f8a25f302608e25f9e25e3625c4c25eea25a3a25b0c2604825e0425a80259fe25c6025a6c25d6425aa825aa825e4025c4c25b2a25e0425d78259ae25cc425b5225c0625a1c25aee25ae4257562579c257ba25bf225f622592c257ce25cb0259e02595425bc025a4e
    x42 902 ?_ ?_
  · decide +kernel
  let x43 : ℕ :=
    x42 * 0x89dd398cbebb58ba2930bc0ee399caeed31539203d35a1ce8d4b975fcf9efcea6e3589cf020cfd1e514f594f214f6f107409cac97094fda455603e00612520bd08705857ce10659870eb92a43d444150acf8d492c868e2197c49946e9408a5cb91fcd833d283a013e7b151889476450c8c9c127cbd3c942863ba08e7f4f2eb2fce1cf914f657979b7964886841e8755d592cf53a150a0f003d0b201075bbebfdfa0a65b35a9a1817d3f2335482cc59cfb7efb2c74dff470c7b03039c69116c84e341d2bebd23ce89c3b48f14567d7fa6a33e8ac8e606e2711506ce0a112faa2736abaf5fd14b42924cdf9375ea984c290cfa42a6af0384e308b76d4f5296c014e503ebbbfa9ec836902042785500c6a5e10dc4d6e8ab8f2ec642e89a42f3e84dac7a560c5f2dd8d1e0499422ee22ca45050ca2d3b9db90e6a469e1b254e5398e5ff3f5ec310000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 16 170 x42
    0x278a827bbe27790278bc2788a27a42276e627bd2278b2272f42770e27b0027ad8277ea278b2274d4275b0278302789e275b02783a27858277d6276f02770e2772c278b2276642775e27ad82783027ab027812272ae2786c276822762827682276dc2725e2739e275c427614274ca272a42775e27600276e62752427498275f6272682701a273bc274342770427506271e6275b0275242760027452271be276aa2740c276dc271fa27312271f02745c2724a273582754c273bc27402276dc273122709226f7a273e4273ee271f0270ec2714626fb6274702710a274662720e270ec2716426ec6272c226e4e272362719626d7226f8e26e6226e7626c462714626e7626fa226e0826a5c271b426d4a26e58273122733a26f52270f626dae2728626e2626b6a26ed026f4826f3426b1026c3226d7c26c4626c5a26f66270ec26fac26c64271be26dd626b6a26cf026b5626b8826bce26c5a26a7026fa226e3a26e262716e26a20269c626c782680426d4a26aca26ab626de026a0c2689026a8426a84267c826c0026854267be2684a26ac0268cc2692626b9226b60268402697626b7426dd62649e26a34
    x43 732 ?_ ?_
  · decide +kernel
  let x44 : ℕ :=
    x43 * 0x2efdb47a052d55ba82b74f4cd75e45cac4138ca8ea1cd2246f891052cd901f9e28e616cd5f260ca593cbb7ec2be5569c8162303b14529ad3cf24bf9624d7848ffcd338275a5201e9de02858e8c70bc3edd624164938ea44a77e83ea88ca9cc15cf0b893e378f9f3bc01e13aba5d7284fc2e0d987d7b9de81d89113e075d98b2291c28c69ca188ea3c411def8b71a1723424d8ef842cb0bf71cef58c687ac9c7fa8b2cb963009da8d2aa477c891eae453e895c9a4655d8d849fc624a5c51c4944c670b49602ae8cd69afaa38a6ba0f2fb50b67fb91822677bb435b3ca75bdcbfb086c6fdf7b5d3497fe06f7bbd7fcd575a47bd4b4341661b28b55928fd26435af4730c9a16df48b535658e0dc952caa44c193cf6303cedbbd38d7ec0153e421dd702641f442062a108775b6c9d0182ec7f07e75606cec64e665102a97878e0ae99d605f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 16 170 x43
    0x28e56289a628af0284ba28f2828bd62894c286222887028a9628ca828b3628af0289ec289f6288202824428898288f228776287802880228d6628a6e28726288c028a96286e028a0028b6828898288702837028654286f428898284d8284e228780289f6289422824e287b22876c285b4281ea2851e287a8286cc28492286902851e28578283ca283702880c2835c2860e2851e283842847e28654281a42847e2874e28564280962810e281fe2832a282b2280b4281b82814a281c22805028154281902841a280dc28654283b6283662813627e8427fd82831627ce02832028118284ba280d227ea228050283ca285e627fba2809627e2a28578282302815427e9827e8427f56281fe281402830227b2827e66280be27e2a27c0427cfe281d62815e27ea22811827fba2806e27e0227bbe2811827e9827cd627d4e2809627c042813627b96281d627b0027e6627de42805a27ed427c2c27b3227e9827bf0279ac27baa279e827cea27ea227af627dd0278f827d44278302797027c9027dda2792027c7227fc427e3e2787627f1a279b627c0427a6a2779027af627cc227cb827cd627a382788027c90
    x44 562 ?_ ?_
  · decide +kernel
  let x45 : ℕ :=
    x44 * 0xd662e7bbc25517f03dac2194b5e1b8807ad443f4cadb84d6f7935c2eeac5adb76eb79fb00b56013d64b665ea2eac449f8a4dd18d3dbacd063238eda11b3c04a8bd92750f9b8a338adf7e3fa97f25a8b81abb6fa2d4c7a8b67933810343e3d516bda05496c2f6115edfda6cf3acc283948b077d24b4ad0399136033d48fdb64eabf4129912dafa06e909516670d04e7d0175cc77c4035290d2a93c23fdea9aa5ba3a76cd61e29b342766b0ff74d815e5f037a9f9c854cbf18d44f3aac0f12f0dc8f7d1894f213b20f8fcf7e523e67c3aff65df93d927cbfe8c53f9f1404e2e62f1211dc1363f45c61f856e3a9e1dbab819b590b8ea6e18dd9092aebed32f2e38a4e8dd332875243df50b0720adbe4d458dceee3ab6794b97821ef1a0945e4fd4759aa609da7909c7d2708f9fb68bdc8bd80e32e42feb04c65fe3259d69fd8615b6edc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 16 170 x44
    0x29b802a13e29a2229d062993c296b229810299be29d102993c296bc29a9a29c4829748297a22959029cd429ac229ac22989c2990a298ec2985629cc029a86297fc29bee29a182984c298a6299a02991429a222960829b622987e2959a29a40294be2951829860297022975c2943c298a629414296da2967629392292842940029874296ee29806297a22941e29360294502970c294962955429770294782963a2991e28fbe29400292162936a2922a2909a2939229630296302924829388294e6290222962629310293d8295682932429126292842965829388291bc295d6292ca2940a291442927029522291e428f7828c082936a28e2429158291082926628fdc28f32292b62901828ee228ec42916c28e4c2920c2911c2920c28fb428e9c28ec428fdc29112292d428ca828a1e28e1a28e4c28bae2932e28b7c28b54290b828e382904028d6628b5428b2c28bc22914e28b8628bea28df228a3c28c8a28da228aaa28b222900428ffa28e1028bd628e6028adc288c0289c428d2028b7c28a6e28dc028b1828b042894c28bae28b7c28c1c28a0028e1028ad228c0828aaa28aa0284d8286c228db6
    x45 392 ?_ ?_
  · decide +kernel
  let x46 : ℕ :=
    x45 * 0x328cfc919d1eaf2465d51406bf8a4580dc98b0e53ba4c7aab8a30d20884269a1f57e0261525ba972b0a9d0e9ce30c658b73e98c1cdca4a5a20e188cb37cc78432761924c4578ecf9c8ce96e9c09b1d1967a31e848c794450a4dbcbb33ccd44db7d10a149fb9593911d3f9424255a897d4b1d8a22e16d156ace6fb7be6587d3d3f28ce20158208e8a8b54447fe643472ed0b302e2a4789f848bba5fcd42d52808ccd157ac307ad94035f335185463a3e7a3912139181e07e1bbd30827673f5dae795cca81fc50397f4d722de9c5f2f16cc2bcd922fa73fabb6a8b67c3becd189b42893dbc210b90509a4b62a161655cc6f21fcab4df5442444038b4b076b36075b426046e413c3590a974f26a75f94e5aae2161aa1e22e81fd5a10e131b038907fc89f58f765d83d546a2e43ce6bbf2b22fd499ca547ff233190ec20e68c1ff6caae4c0593029044f300b00000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 16 170 x45
    0x2a6982ae2c2aaa82a85a2ac7e2aa3a2ac562ab342a9222a8142aa442a88c2a5262aa122ab5c2aab22aaa82abd42a79c2ab2a2a6b62ac382a88c2a6202a8142aa262a97c2abd42a6342a6b62a9902a5ee2a8282a5ee2a9f42a6982a7ba2a6702a9fe2a5122a2e22ab202a6522a7062a7562a74c2a15c2a6f22a5a82a5e42a3aa2a6d42a77e2a6ca2a51c2a4e02a1de2a7ce2a0f82a8322a1342a40e2a4682a6fc2a7062a6de2a5e42a24c2a26a2a10c2a58a2a2ce2a1ca2a4682a68e2a47c2a4b82a4f42a35a2a3142a5bc2a4fe29e3c2a3c82a30a2a5f82a4ae2a7422a1ac2a3142a26a2a0d02a36e2a24229eb42a60c2a4042a2922a3c82a2742a36e29dce2a16629fd629fae29a9029ed22a0e429ce829bb22a29c29eb429dd829c2a29a6829d102a03029fea29a8629d7429de22a04e2a0bc29cac2a0bc299b42a2d829c482a10c29fa42a27e29e3229f9029f5e29e3c2a16629f04298b029d882a03a29ad629be429e4629d3829df629dec29bf82a04429c1629f1829ce8298ba2984c29d2429c9829dba29f0e29eaa2962629cfc29c5c29bf829be42969429b1229a4029b1c29f8629bda2973e
    x46 222 ?_ ?_
  · decide +kernel
  let x47 : ℕ :=
    x46 * 0xc2d850ab96d11805cedceae8d96b351cbee8c7892e083e6935becb38a5898e33864bbf61cae14bd77e37199633114deff4c83c349b2439ba26062eaacc134d9633716cc58e2110cc60e8feb01cc3fbb0095cacb20285a23db97c7bb05da1021c61a3083b6a3e85cfc070bea5c4d0833851095b0c3715b62afeb9afd475b4ccb20f6871f518364ec7087674ab45f7ad77c20cebae2ce4aeb380db2e44bd6c15aa712cf1581fcfee1fe05d6deffa26c43ed71d7f0171c2f7da52ff1e0e398b3ddd173c18237966b9d8a96c53b5d4f5ad3f2d26a06d2cebcbb3cdae829393617d641701324d4b5b2f5336f76c93604395bba8611bcc45d8ee13d8ce4b0ea3303df8c2a2034953c33a6d944b5051706b35e2c57a246707a20a0cf136e1146904f9d00af2e6601054a39f09181b6ca498807eff27ca8995351dd07e8d1818309e6315d9e6c4c7e2edfd200000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 16 170 x46
    0x2bc0a2ba162b9d02baca2bb1a2be262bcc82b7282ba702b9082bc1e2b9762bbb02bae82bc8c2b87c2b9ee2b5de2bad42b85e2bc322b6922bd722ba342ba7a2b8542b7aa2b8b82ba3e2b9622b94e2b71e2b6b02ba3e2b70a2b4802b7142bafc2b93a2b9442b2642b5022b5b62b67e2b8722b9262b6562b7c82b4e42b5022b4082b5982b4e42b80e2b5d42b0a22b5342b3e02b37c2b7282b70a2b43a2b5842b75a2b2be2b6ec2b7462b48a2b5f22b7502b4802b4c62b8402b0ac2b7142b6382b3682b05c2b3402b2962b55c2b6e22b43a2b4762b0de2b0162b3d62afa82b16a2b2fa2af3a2b3b82b0ca2b1b02b1a62b4122aeea2b30e2b2fa2ada02afe42af762b3682b25a2b3e02b4bc2b2502b3f42b2d22b0982b07a2b1742ae182b02a2b2502b12e2b3c22b3722b0c02b0162ac562aefe2b2f02aea42a65c2ac422b1ba2af122ad142aeea2acc42a8f02b3a42ab662b0c02af6c2abac2af302aaa82b0202b0022af6c2ae042aeae2ae2c2ae682aeb82b0162ad962ae402ae0e2ae7c2afb22af3a2a8b42a9ea2ad822ae7c2aa4e2ac382ab482ac102ad822ac562a9f42ab522a9902ab0c2abd42b034
    x47 52 ?_ ?_
  · decide +kernel
  let x48 : ℕ :=
    x47 * 0xd652e6f4df1b763f04fa0833f06f8c38880bf42f1dcabc365e85506a363c804f09b8ab736b147116db7beadb2643dd152802c2529d586d0a37ffd8550412a430098ea99433e5e02d70f5fe78386613a51c683b795952c65bb30682cc3dc74cdf05ea80d55e0000000000000000000000000
  refine prepend_block (by decide : 1 < 11) (by decide : 11 ^ 3 ≤ 2048)
    (by decide : 2048 = 2 ^ 11) 16 52 x47
    0x2c27c2c42a2bf2a2c25e2bf5c2c13c2c1c82c1a02be302bbba2c0602c2c22c84e2c0ba2bcfa2bdea2bfb62c2402bea82c07e2c0f62c0742c1d22c0602bcaa2bb602baca2c18c2bc1e2c45c2bc462c1642be942be622ba0c2be9e2b6c42bbe22bebc2b6ba2be6c2bb7e2bd9a2baa22bde02bee42bc962bc1e2bab62bb422b7f02c13c
    x48 0 ?_ ?_
  · decide +kernel
  exact trivial_path _ _

-- A verified 3433-step path. Each checkpoint multiplies the previous endpoint
-- by the product of the multipliers packed immediately below it.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem survives_13 :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ i < 3433, 2 ≤ digitSum 13 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 13 (a (i + 1)) := by
  let x1 : ℕ :=
    0x367774214adb2d748732ecfee2076fd997c76b778d249e55e3bc6b0de587a7ded94f30e0c180421f72be74be01c2bc8b2f8077994df161fbc7215f8890800aa999993022c2c188a3c347b463c9292f4e45bb4f2a4d88e58290f107da4f8c1493b463db37a1704291c20fc338f8532f91dee1dce4600ce328f3262b99a22c15cf843b86be980cab16324bddb2fcf00de6334ffc7cea73f6ca75113ecccd8a8358e58b726db42c19e6e331c12db494bb7bd752147cea18bf408cb56c22cfb3044673e1d42e6a1874de09e6d72655eee2b2659a7e126089b710e6cf56d61d6e032f566d0016469d4faad7212e20c3b952290056f24efa596acfe600cd77881c9f0ba845b80025b860745d6f3c6041a39dbd19ac6f61684516334128606fe948e0ba5bff86571d4ab4058c813324ef955653505c19de5fb66c90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 13) (by decide : 13 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 10 320 1
    0x014e80149401500014d00147c01470014400141c01530014ac01434013d401488014a0012f001380012d8013bc013bc0133801308013740129c0135c013440138c012f001338012d801320013800132c011d00126c0123c012900120c0123001200011d001284012000111c011c4011e80118801104011ac011640111001194011340117c01110010a401194010b001188010a4010800102c00fb40105c0108c010d40109800fc0010680104400f9000fc000fcc0103800fc000f7800f7800f4800f9c00f3c00f6000f8400e8800f9000e7c00f0000f6000dbc00ef400e6400eb800e8800ee800d7400df800dbc00db000e6400d3800d3800e0400d2c00dec00e0400da400d3800d2c00cd800ce400ccc00d2c00cd800c9c00d0800c9000cd800c6c00c1800c1800c9c00c4800bb800c0000b7000bc400bf400ba000bc400b3400b7000af800b7c00b1c00b7000b4c00b9400b1000b6400aec00ae000b4c00a9800abc00aa400abc00abc00a5c009f000a2c009fc00a2c009a800984009cc009cc009d800a6800984009540095400990009840095400900008f4008ac00990008e8008c4008a0008c4008a00086400810008b8007f8008700084c007e000858007ec008100077400810006fc00774007bc007bc00774007980070800750007500075000714006e4006c00066000690006e4006d8006b40066c006cc0069c006fc006840063000654005e800594005ac00594005f400630005b80057c005a000570005ac00504004ec0051c004f8004f800510005100049800504004d4004c8004c80048c00480004440048c0042c0042c0044400420003f00040800408003fc003e400408003b4003c0003b40039c0036000360003180033c003540036c00324002f4002b8002d0002c4002d0002e8002880027c002700027c002880024c002580021000240002580021c002280021c001d40020400204001d4001f8001b0001b0001b0001800017400180001680015c0012c001440014400114000fc0011400120000fc000e4000c0000c0000d8000b4000b4000b4000840009c00078000780006c0006c000480004e0004b00021000210002d0002100021000090000900009
    x1 3113 ?_ ?_
  · decide +kernel
  let x2 : ℕ :=
    x1 * 0x2d757b46e4b814ffc758f370960e553c7fe9817fa746c9e51d46de70681c0691d43e578d344108797076d1a835d88441a1523d31656ff4b7a97e59b25d57a1b52555f0a30f38ee765ce50c179b4ec761e78af9b0e34ef068f768a4624854d55977a01e43c808321c285339ea2924d734236733edaa6a99b4264c79e8b2ab113fb6c8773b5352a7c9cf01a9303d611acfff5d9037c8305026358cc2cc1987d417a9d2564b926e9b018436073b9773287ffe8d0a1fda1b022bff774d9b3f74b23cb3ee83a7a8807ef4c01f309982201d0e2c3557a1776bdc45487a9cd8d49b5cca4fa44c76471e192eee5e1ceb84cf4e106a5b789d944e14d188818c0f6fc204db6035c42e437889ea8a188b3f90fe46d6f068dec058a29325c901a522b17f902a6081d815b6848b13a5f5d1fef6cfa62b72f6fc37c8bac8b6965409654dda6e542bacdbea8224bbce8f189a8984e4247e365f8348490bdc3dd22c436fa7c23c59c100dc9d720018f2c580ceb9fe00cd3884d1237fac8632e336077589c7f60758942efacedd9f260608c620b59c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 13) (by decide : 13 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 12 320 x1
    0x0300c02fd002e5002e8002ebc02ebc02fb802ec802d2402e2002ce802e2c02e6802e8002ea402d4802cac02dc002d7802d9002d3c02d6002c4002ca002c7c02ca002c4002cac02cf402ce802be002d0c02b8c02b8002bbc02bbc02bf802bf802c1002b3802d0c02bec02a5402be002c2802b1402acc02af002ab4029d002a6c02a78029a00299402b5c02a1802a1802a6c02a6002928029b8029a0029dc02a0002a84029340297c02970027e4029940288002730027b40285c0285c02820027b4028440290402850028440273c02868028200276c0271802838027600275402754026b802640026ac02754027600279c0276c02748026940270c02670026640264c026400264c026100255c025800270c025b0025a402580025440249002490024f0025f8025980258002508024c0024f00252c024a8025e00246c02418026700243c0237c024300237c024480231c0246c023640233402358022e0023ac0231c0240c02394023280225c02340023580228c02280022800216c0227402298021c0022c80220802100022740214802214022980210c0214802118021a80213c02094020ac020dc02118020e8020ac020ac020c40201c02250021b401fbc0207c01f74020ac01f5001ee401fd401f740204001f2001f9801f0801fec01f6801f1401ee401f2001f5001ea801f6801ee401ea801eb401e1801e0001e8401e0c01e0c01dac01d5801e7801d7001de801d9401d8801d4001dac01d5801d7001e5401c6801c4401d6401d1001bd801c6801c6801d0401c3801c2001c8c01bcc01b8401bd801bc001c6801ca401b9c01bcc01bb401b0c01c2001bc001c2c01b2401c2c01b1801ab801b0c01b1801a4c019c801a88019f801a4001ad00192c019a401aac01998019e001a1001968019c8019e001a280190801a04019bc01938018780195c0196801a04018c001824018c001788017e80185401944017f401878017e8018180183c0182401770017f40176401860017e801830017e80176401770017c4016e00171c0171c01710016f8016bc017580165c0165c0165c014f40169801638015300163801650015e4015a80162001518014dc01590015d80160801440014f4
    x2 2793 ?_ ?_
  · decide +kernel
  let x3 : ℕ :=
    x2 * 0x4062c2ea8a3e64a748c609c60b22905cc44d53597505d9893c42da75be1daee8e269b1e60ee7c300c7e15203e2385af05d5a38f47bc0c4fceee2b96512ab69e37ee0f7e51d037f9b47e5a2a470e15390ce3918a86c46d79ecad301919314699c274a70e5edbdba59ecd1ae0ffcf5075b436837e8665931747556c307ddc533b177836baa5897ab5d6f7dc1fac5451e06a10b5d8d1d81863c573f74db4ec860e3cbc734790567d3ce85c70b2ef608331b120af9a1c90df7397ab9c1359a1864b17f949bc250a7fa3c80f43738097084f3b18806e6084580d63a8f4149e05cbfd7d207aa6ffe50bca4ddbc1527576de10aed256b123c1358727c377e4b9a8f1fdd963c60087be5e5d8874d392d4bc0fbfe5803fcf67bef31a63aa8d00e8f132e32da58a22add19023cede2280225d25d33384f9999a0e1145d714b6f306dc02f957f66c4692f70ec79907e4e60f07179647b1c18263b59eaf1c809e0fbfcb46dbf24653d4cf64fa78951cbb7dbcfb65c8e793c6ef03a8b563c540ef107f42f92589a33f03319cef27b671acc8692b381d3cfaef62fbaf27681d9b6e9b4be51868b01727903bfdf4d6d0d81b1e975a9f8b0ee92c0427000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 13) (by decide : 13 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 12 320 x2
    0x04a1004adc04b4804a34047a00492c049e004a3404ab8049e0049e004914048b4047e8049800477c0495004a6404950046c8049500488404914048c00498c04938049e00480c04800047e8048840494404848047e8047ac0477c048540451804704045e4045540466804674046bc0468c0465004668045d80465c04464046a404668045c004584046800459004530045a80460804560043bc04530042e4044880444c04458043f804374043ec04464044ac043f80456c0435c043bc0444c0421804434043f8044f4043f80442804368043a4040d40437404314041f4041ac042d8043d4042d804104043bc0436804158041ac04314041100426c042fc041400409804140040bc0402c04194042180417004080040c80416403fa803ff003f6003fa804020040d40401403fa803f3003edc03fc003f4803f78040bc03f4803f1803dd403e1003cb40402003e1003f7803e0403f0003ea003ef403e9403e2803edc03f2403bf403e4003de003ee803d8003d9803d6803e3403e2803cd803cf003eac03de003d4403c9c03c4803c0c03cf003bb803b4c03e0403c6c03ca803c5403af803c0c03c4803bac03b7c03bb803ce403abc03b0403bb803a7403a2c03b2803b4c03b5803b4c03a200395403a5c03a98039f003bc403a9803ac803b1003a38039b4039b4039900399003834039000393c038e8038880387c0391803810039300384003870038b8038a00378c03858036b40387c037d40376803858037800375c03864036d803720037bc0372c036e40375c0366c03684036300375003660035c403588034f803660035640364803504036fc034c8035ac03594034d4033e40363003540035280348c03570035640345c035700348c033cc03510033d80345c03480033cc0345c0339c03450032d0033b40347403420032e80346803318032b803408031bc033480326403204031e0032e8031f8032a00327c031ec032580321c03138031ec03198030cc03060030e4032700300c030e40312c030900305403024030b402fb8030a80315c03048030c002fe803030030780309c030cc030c003030030e402f940310802e8c02eec02fa0030a802f880307802ef802ebc02e14
    x3 2473 ?_ ?_
  · decide +kernel
  let x4 : ℕ :=
    x3 * 0xc95139ca2ae0759f27d9e7f06aa1a6b7d220b578edb3fb51a47f4c10019efe86e19239649daeafb751416ed041d322fa3244235a1d5ee68201ec13632b68517f3e2ed2fc8b9d58a6009270237938f3ec1dbf171402b72e0b2b32b9350bb277da1f139fdb0494b299c30143d23fab92ba142397ed4ea4d485f424dfab28749f102fc6d885386d8c0815fd7dd0c68ff3410b2a5c62ded37dbac619f962e8f56d58f52ece33f47d3a9a4691e86be3ba761d38705fe277cb0778803e914b1b916dc26560d23946e49a7e1ae0aa047c9e32da16052751734fececef4a72a179de3e94fb9fddb6ac2e71a05b75e1ebbf8a9676cbeb960c69b4651daf7d8f5e1037198ec4ae44fc9206bfb7bcc7726219d84e77c16d188eb5550289fc6a66835a2619ae593386bd694ddee6d4cec0a6ca8f1fb4e6745e9ebd0b7ae7c7c9b28af06594c2db51ef5c3b5cf2aa8dcee63ad9b168d41fd69adf5d91b4b7d461e7900df1fa27b573372e03182fa87f7f0a69b63e2947f6ff89f5a7770d294a0febbf4799a98565c71b91acbec028bcf1a6b100f3362a7ac20ebc00cd3df78145687f92297dcc2964a74b06babfc5d003cb3cadc832d30eb58841511d30b2f48f177c5386afec93989b3e307e37446398e5ee6b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 13) (by decide : 13 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 13 320 x3
    0x067a40657c066d80653406618065b806534063180660c06714066300666c064d40658806660065ac065d0064bc066840634806420065100636c063b406318064d40657c063e40621c0642c0638406618064ec063540642c064440647406468063c00627c064080627006210061f80627c061f806330062640630c0602405fe8061e00628806534062ac063480625806414062ac0624c061b00620406180060840628806180060480615c060cc05f3405fac060cc0604805fdc060a805ef8060f005ec805f64062040600c05ea405e8c05fe805ef805fc40607805f9405f7005eb005cf405d2405d7805de405df005dfc05e8c05da805c4c05cdc05e5c05f7005e4405e0805e3805d2405dcc05ee005d0005be005cdc05cdc05ac005c3405bb005e0805e0805c6405dd805cc405cac05ba405a8405a6c05bec05c4c05b4405b8c059a005b2c05b5005a8405a9c0592805b0805a5405b0805a9c05a5405c04059a005a18059ac05c1c05b5c059ac05964057fc057b4059e80579005b74059280597005a30058e00591c058ec0584405844059dc059f4058200584405898058200585005910057f005850056a0057000574805724056f40573c057b405784055bc056c405634055b005670056340558005664054e40570c055f805598055e0054b405688055e0055200534c053d005598054f005550055ec054d8054c0054cc054a8053ac05490053f40543c053d0053dc05310053b80525c053ac05304051180539405214053a00542405430053400522c05274052ec05394052a40525c0510c052e0051a805304051cc051a80511805364052380531c04fe0050700513004fb005070051c0050b8051b40513005070051b405088051cc050e805148050700504c050040518404f9804e3004f2c04f2c050580504004fc804dac04f1404f9804e6004ed804e6004f6804f0804e6c04d1004d4004f5004dc404f1404df404f2c04c5004f2c04d5804cb004e1804e6c04c5004bfc04dd004c0804eb404d8804c8c04b8404bfc04bc004b2404d1c04bc004b6004bd804c1404b0004c2c04b8404ca404adc04a940498c04b3004aa004ac404b0004ab804a9404aac049f804a1004a7c
    x4 2153 ?_ ?_
  · decide +kernel
  let x5 : ℕ :=
    x4 * 0xd945ed07eb926a11f5b382bb2eb0c5a240f510cb4d48d798a077c8296e62d80131aaf164ad650584f244fc8b4886edfeaea317dadf1d6358ab09cdab0ff50baee2b02111c9d93a8c1d0e9f9d85af3d9a2e738c20148e30f0f13e7a3233ccd9e75a92afc70b1b7f7124a0cf14654876eae8637368f01e6f1ba10e2050f4f4dd31986604c2f0cae5d976e02461cd379af096d31bda05bb3b78163edf61ce5acad0244f3256f1b2840afafbcecc914ee1163e474822788dfec9ea6f0bfc21c770bea49d1f19cb2d26990cd5718a4bf76676ebcb133733c973956b2085115c59b6dc6f319a4243b1ac8559aca3f0bf4ca5104aa82ca61ddbb9d444c800026fb48f3840d4afcf3169b262c2d2df1e255c0e9bf072517853f7b748376503cf4b0041c729c966f1ac87d50a7622c08dc46e948ef2efc0f01f9514025dc44493e9e223fe8f63f3e08b6026b116b32d6513066c670bc38bb2ce2d58d04622e24ca4c483b280dfc77c032c5fe27339c60e2e72928aa8aeef06b778b304a263436d88e615f10d00ec025b1dbebc433ffa673939939289afb16139928e8f3766e5176d1ef028ffc34f36825c3e6fedb8e7429fa81a8c213cc37943ad91cad90d5b9b6116de2ec710f713d4f29066026ae5e7bb9526d4f8787f7f1797cd5bf974c1fe60e1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 13) (by decide : 13 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 13 320 x4
    0x08658084cc08424082f8084f0084fc0834008400082c8083dc083e808370082bc081c0083f4081f008358083f408154084840823808340080700825c0836408034081540819c08094080c4081f0082380826807fa408238080ac081cc081b40812407f4407f50080640848407efc080100807c07ef00816007d1c07fc808238080880801007e3c07e180807c07fd4081180802807df40801c07f8c07ef007ef007dc407f5c07ecc07f7407f9807fe007f4407df407d1007c8c07d2807cc807bc007cb007e0c07ce007d7c07d0407d2807b7807bb407b4807b2407cbc07c7407cbc07c9807cc807adc07a2807c1407bb407d0407ad007a6407ad007c1407920077e807b3c07cb00797407a4c07b3c07a640798007b54079f807a1c079ec079bc07ab80796807a1c0798c078840768c07a3407878079f8078c0078d8076d4078c0078c00782407944077f4077f4079500785407590076bc076e0078000762c077b80750c0786c0781807710076bc074dc0772807620076b0077c4074ac077100762c075480762c07494073b00741c077340761407530076c80741c072e40744c074400744c07428072a807440075f00735c075240745807410073e0072a807398075900734407230072d807440072180726c0729c073f8071700714c0735007470071ac072180729007260072cc073740717c072e4072b4070bc06f78073680729c071b8071580719406f180713407098070f8070140705c0711c06f480707406ff006ffc070a40714c06fa806e4c0708006ee806eac07044071e806fc0070c806f9c06ef406f0006ee806ef406fa806e1006e3406d8c06c6006fb406e4006ee806f3c06dd406e3406d5c06e4c06d9806edc06d2006f0c06d5006c8406be806d2006aec06dbc06cfc06db006ccc06d5006d1406d6806be806d6806a2006aa406bf406b1c06c1806b6406b9406cb406c0c06b4006bf406af806ad406c84068580699006c3006abc06b6406b340699c0696006a2006a08069f0069a806948069900693006a4406804069e40693c0693c0693c066fc0687006840068940682806894069e406720067980669c067d4067f8065a00677406834067d4067c8065940654c
    x5 1833 ?_ ?_
  · decide +kernel
  let x6 : ℕ :=
    x5 * 0x188e82fd8e81bd8bc77042e2be240e8716adb49071b167acea0937c97362c7dbf2818be2c60845138ff4fc4770823debb5520d06d15f519322553027da910bbb304f8d5aee555409aae5cda0debb3aa8a1ec48f60b2294a1699357be7e9036dbb98e4f3e9d5f68dc392518892d5212ea4a02b55398763b2141b14cbcd23854b0254a7d723b77a02a1e245851578a0f3e2c598bee512976b2b4c977e6148aab91854d186f783420036307583d970081664fe5fb5ba2d17aa492409988e3d790363f251d9a0300909325986126c2eb1eb7d5cd9a025f5880459cd2de82dd437264aabaa96f6a02f6a07dff756c472c6d44117c842b23de23d1a1b114f7d5dcff2c6df7f643ddde9085df38ad106c98e13d9626dd77ea6a5dba234cb3402f70877e2d6fdcc4a91d18bbf65374ddc09478217fd2d0be9d91403a33fd1ad8e3d9ed627919887a815fa064ed9a4781886c8920105ae5ace5284fc5f0f9b3364eaacc00a159778f7ee502be77718b5dc72a803b69be22360d318d46d9d5ac69db6997b759f131c92cd6293f987d4ef8e2fcf551f78f8de300e507d0333386de4839960bbe12a0c8dadeb37b41c6a8244ec1754ed33d0783f85a32af765b948853ef87f6141bade65d734b0564ce793859e551fd805aad21dc53bd054d579cf42c2a8fcee6ff58d90e274dce24120f6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 13) (by decide : 13 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 13 320 x5
    0x0a1d00a1ac0a2000a3200a29c09f000a1a00a0ec0a17c0a12809f900a2600a2300a2c00a0200a0500a2000a0e00a2f009ff00a26c0a1040a0b00a0ec09ffc09edc09fe409d9809ef409f8409f240a08009f6c09ee80a06809eb809e1009fe409c3c09f4809f3009dc809f3c09e1c09e7009c480a02009d9809eac09b1c09da409d7409bf409da409d7409c3c09c1809e7009f6009d3809e4009a8c09f0c09eac09d3809c4809bf409b9409da409b6409b6409c3c09b6409e1c09d8c098e809a8009bac099f009d5c09ae009b5809b28098640993c099f0096a809b1c09a8009a5c09a2c09ac8099fc098ac09a440999c099600972c09b4c0982809aa4097500992409780099600978c09954098d009804099480984c0996c0985809720095700966c09504097ec097bc097d409a8c0966c0972c0981c0969c09660097a409660094d40954c09750095dc0956409600097200977409708096840942c093b4094b009384097800961809414093b40953409510094200948c09498093b409210093b409384093fc0948009300094740930c09348092e809324092e80954c0942c0921009558091140951c091a4091d40925809210094440927c091b0091a4092ac0924c090900903c08f4c091440912c090b4091a4090a80912c08ebc08ebc0936c08fdc090fc0923408f34092b80901808ff4090cc09000090b408f1008ebc08f5808fe808e44091bc08dd808ee00918c08fe808f1c08eec08f7c0906c08d8408ee008e2c08e6808ea408cf408b7408e4408e5008cb808a9008d5408dfc08e1408df008b9808bec08b3808c1c08d1808e5c08bc808b2008c1c08a6c08b0808aa808ee008cc408cf408b3808bd408ae408c8808a90089c408a7808b2008afc08bbc08b4408ad808b44087cc08718086e808a9008ab408bf808a60088b008a3c0879c0891008a7808850086b808a54087a808784087e4088bc0894c089640888c0868808700089e8087300876c089a00889808760087f00860408718087a8088ec0872408724085ec08754086340867c086e808424085b0085b0084cc0843c0867c083ac086580873c084cc083c40855c085b0083f40844808454083e8083700846c
    x6 1513 ?_ ?_
  · decide +kernel
  let x7 : ℕ :=
    x6 * 0x7dcd675f02784f3ecc23b7fe8cdd0628c4da29d699c98c2d15220f4c6600826e3c6e730188c0533c24872e947a7304b8079705e986d0533d57b28654c42e544e097c5a4cb39c229fdb99476ee5ee9e57edc72795628348130d0ee7d7cd09f747e0cb819e4ff4fe8cce596e003b5ba713d627611fee134dc02c01b80887fecd588c19f8f6612cc3f410b0c8498524eca7c2ccb21ffe24f22756c5aa8ff52ab1b9c9427689a1092ad7f5481ca8ac8857b4c9f6fddf69bf292866ff8bc1c8704b4fad6496e35e7ae10ab10e2253dde669f35cafc1847245dff011db7a36977caf594bda89148282d47d6b238c83fb2be31d0c81e7656c7f9d30d703a56d55a9fac27eeb52cd978452be4b398b06b63f5459cb9bf079f4817c10af5a738a4e64c9393a09cc1a8dc0c10b27329316a8ad105f359ab5d888513466c2ac81e30b594426846eae0bae256eb7a914dfa1162842b4358d2ed06afc2a14dc3268ebf417e82815e9026d2836de24282cbde391c89d01988e871fb7ed0e85c6f8abf985c3049bd94c6d50de152ea9b63ded307d376655657b2a58da65f2bc0a2e39487037c99b3af0f8753809259e11ad05da6b14812d61032f9415b99129e0fa17f2d5f7124a8409022d74af1774fb394dc6ae156ea05cba867dbe44ba9cb317ea82080705e6ddbfd0eb0eb539eef1c3579e349d0fa5eaabef991d8d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 13) (by decide : 13 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 14 320 x6
    0x0bebc0c1500c0fc0c1d40c0fc0c03c0c0e40bf280c2dc0c0780c1980c2640be5c0bfa00bf640c1f80be5c0c0600be980bd780be440c0c00c0300bed40bf1c0bf7c0bf640bec80c0240be8c0bf280bf400bc700bd540be500bdb40be8c0bf580bd180bd480baf00bcd00be200bb800bdf00bcac0bc100bb740bb2c0bca00be2c0ba900bc940bd6c0bb800bae40bc700bb8c0bab40bca00bb2c0bab40bc4c0bc580bbec0ba900bb8c0b8440ba480bc1c0b85c0bbc80bbe00bad80bad80b9ac0bad80b7a80b9580b8ec0b70c0b8680b7b40b9040ba300ba480bab40b8d40b7a80b9b80b85c0b6ac0b8ec0b6040b6dc0b7a80b8b00b5140b79c0b7d80b82c0b7240b61c0b7cc0b73c0b73c0b7540b6b80b76c0b7000b6700b64c0b6f40b4900b4240b4480b7300b5740b67c0b5bc0b5ec0b6f40b4240b6640b5b00b5ec0b4e40b4f00b4900b6340b5c80b5200b4600b4300b5980b28c0b4480b3280b31c0b43c0b2f80b4cc0b1fc0b4a80b3100b2a40b2740b46c0b49c0b1e40b1180b5140b2080b0b80b19c0b2e00b2740b2440b4240b1300b3280b3c40b0580b4180b3280b1cc0b31c0b0a00afbc0b0100af140b1f00b1900b13c0af8c0af740aff80b1cc0afe00afbc0adc40b0040b0400afb00adb80adf40ae300b0ac0add00af980ad100ada00ae600aecc0ad640adc40af740b0040aea80acb00acec0ab480ae9c0adac0ab6c0ac740ad700aefc0af440ad100aaf40ad400acb00ac680ae000aaac0acec0ab780abe40ab000ac200ac080ab0c0aa4c0acd40aab80ae900ac140abc00ab180ac200ac440ac980abb40a9f80aa880aa580a8b40a8240aa040aa100a8f00ac5c0aadc0ab300a8cc0a8cc0a7c40aa400a9bc0a9d40a8fc0a89c0a8cc0a7b80a7b80a8d80a7dc0a9f80a6bc0a7340a74c0a7880a6380a8180a5d80a9080a6e00a8fc0a7b80a4b80a7040a4e80a6500a5240a5540a6ec0a9080a6500a8780a8a80a3bc0a6740a5600a56c0a4040a53c0a5c00a4ac0a5840a6380a4400a6200a62c0a4c40a6680a3b00a3680a3d40a3a40a3e00a5300a50c0a1940a3740a17c0a3740a5000a3440a1880a3e00a32c0a2d80a0f80a2240a3e00a2000a0680a0740a224
    x7 1193 ?_ ?_
  · decide +kernel
  let x8 : ℕ :=
    x7 * 0x2f0cff4e7cf7c51e5d8010457992ee3fe56e7fb54948aabe7aee908a5c1b4b76cca304056e4c3b5ca6e2f589bf054f7efc1442188bb1af3af6eb7d7bb57739b182dbccb92674de70ee6a2d83b5e0252ff99ef13c0c8c7fce20450af9804f48779cebde6ad716e6359f7a68fe83de9f06552061a0f4065fad341da203eeb166b93795e92a5ded4863426449aa3592e302fc85b5104027e1667b57ce3c02888ea7c2572a08773abc70c438185f6d38c32fd3460695c2c986e95e5f1a7cb1f21da243fa275b38ed535fb9c338eff5ac50c449a196afdb42b0129a9a9ddec503a5223e997aca07d618b10de7f1fea8d98ede6f30f82a189f344c860a6c529ffbd3f2576fcb4480fde32a01d81e68db93e8fdc6dd8046c9f6a1a4578fd6d12829e2b81764ccca5b148824cf869df0f1648ca8b5e9e58b7307221ddb5a6bb045be5362ff714db1eb4acd04facc0caa0ed60c051c0bfdf4c35360055dc613d8a72d44ae836c0919fbca48e0a4c123e7589f99279082d5b75b19cbad6670524ded36e9f8d03d239ea52660e0453ade29ebbdd0f28e563714836927326370fa1be91c0e791818c6fbbc3a268906deab4714f097bd9d2d2cdbf0448882c7aaaabfb7c6839ab11e0912fae230c001998f344a9a6c23e82eac9ce45cfcbe1e896b201fa4c0331d1168c35ecf1eb318bacbcf9e5ab3cbfcc4ed2b78a1381118d222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 13) (by decide : 13 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 14 320 x7
    0x0e2bc0e3ac0e10c0dd400e1f00ddc40dd400de000e0c40deb40e1e40e04c0e1540de480dfe00dbcc0dda00dcf80e0100def00dc800dddc0de240ded80ddd00df680def00ddb80de900dd1c0ddd00dbb40dbfc0dcec0dab80de300dc500dbe40db900dbe40da580dc200de780d8fc0dddc0dd040db000dc800dd340dc680da280dbd80d9200dcb00dc2c0da940dad00dcbc0db180d8b40d9c80d9f80da4c0dc740dcb00d8900d6bc0da1c0db600d9740d9a40d9080d5e40dbf00daa00d9440d9a40d8f00db780d83c0d95c0d6800d83c0d7b80d7580d80c0d6680d8840d6e00d8840d6980d7c40d7b80d6b00d7340d8480d77c0d7700d6380d6f80d86c0d6740d5600d6b00d7f40d6ec0d7580d1e80d2cc0d7280d4400d7a00d6080d4b80d6c80d62c0d7340d5b40d3440d4100d65c0d1a00d4340d8300d2540d3200d3980d20c0d53c0d4dc0d4e80d1580d4dc0d1f40d3980d2d80d1580d3740d2000d3500d4400d2780d1640d0c80d1700d4580d1880d2900d23c0d11c0d1280d20c0d1f40cf6c0d0980d0d40d0d40cf240d2240cfb40d14c0cf840d1340cffc0ceb80d0440ce4c0cf9c0cee80d0740d05c0cfcc0cf6c0cec40ced00d1400cfd80d1280cec40cf9c0ce700ceb80cdec0cd800cfe40cc000ce100cfe40ce280d0680ce1c0ceb80cdc80cb4c0ce400cf000cd740cd200cda40cc300cd680cb640cd8c0ce4c0cfc00cb700cb640cb640cbd00cac80ceb80ce580cabc0cc180c9000cbf40cd2c0cb400cb7c0cb4c0c84c0caa40cd740c9a80cb4c0ca680c9540ca500cb940ca980ca500cb280cb7c0cc3c0c7980c9780c6600c9900c8dc0c9d80c9540c84c0c7380c8280c90c0cad40c7f80c7c80c8400c8280c96c0c7980c8580c8a00c8e80c5f40c6fc0c8400c7680c4c80c7380c8e80c5100c4980c7440c6840c7380c5580c6480c69c0c7800c63c0c5340c66c0c5940c5ac0c3fc0c4bc0c4980c5940c6a80c51c0c4bc0c4b00c3840c66c0c4800c18c0c5e80c60c0c2e80c4e00c4ec0c42c0c3a80c4440c48c0c2d00c3c00c4500c4a40c2d00c1800c1380c3e40c3540c1ec0c39c0c2340c4500c0d80c1a40c09c0c0a80bfb80c2640c12c0c2d00c0840c258
    x8 873 ?_ ?_
  · decide +kernel
  let x9 : ℕ :=
    x8 * 0x4c1e737a4528ad5334046e6fa440d0156036593ecce56e07927118947d0438ee96fbe20af9d1a4250497be244b719bdf4d70dfaaa4489ba1995cf9fcb7f2e608459605e944ecb9776ed0bb9a971eabf59d4215cc4be838d6aa86ea02b78032660634173ecd37a85cf7a03b68958766b6e4bcf4e67ddf8ccd25d024b489e1c7789d58bb09bdbfb47088ead30bf7f62d9195610dadc04fd55a9aa675f456cd8c333ced950f5ed9d218edfb47cb95deecd51081b6c7eeb4b8e89a4caf828461eba9faf99b2a8d512e0d7302f44e8a125cd039eca3ff9f16af0fb3163f77e7838eab59d3e5485b71cec86913949da08b2f158ad173b9a35debef896ac731fab3930a5805ea69a952ab519ed63a183e9083ef6aa2aba173573c86a79a511df00658725b666d5f0c3aae7001f9ef17050d9ac8b21a632708877ed9893044277464e106c9930407a5cf0201302aa99ed9255fc9888a5982d4d672ad0a6b4fa977fa9ece466eb3ce85d81e7ac11d3bb4df99274222b5b900b9f3c1f7e84f136f142796888adf43ece4b4499005e72d86f56d2a3656754b95976b165e1466ac665bc6ac9fdf0a686ab057d4a42de7d848c8f057805b6d566d031395e15ef8036cd0ac299e4303e87f803702e6e7b8f1c65b83b58ab1c15e258e8e5a2afc139e518cc16e1f0d62c2d9d706617988417477b257f42ebe82fc0692c447904cda21868e5b0ef7a64ee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 13) (by decide : 13 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 14 320 x8
    0x100bc100d4100d40ffe40ff3c10050100680ff000ff540ff78100140fcf00fea00fc840ffd80f8f40fea00fdd40ff000fa680ff3c0fd2c0fe701008c0fcc00fc780fd980fb640fd380ff9c0fce40ffc00fd8c0fabc0fccc0fae00fab00fc3c0f9b40fe400fe4c0fc540fb940fc9c0fb340fa380fc840fbb80fbd00fd800fbc40fd080fd980fc240f7740fb340f8e80f9b40fa380f9d80f5640fc240fbb80f9e40fa680f75c0fa680fa2c0fa500f8280fa200f9d80f6900f96c0f54c0f7c80f7800f93c0f7e00fa680f5400f90c0f6cc0f8580f5f40f5e80f6f00f6180f6a80f8940f6c00f8040f7a40f6780f8b80f4380f6c00f6a80f5940f7380f57c0f6540f6780f5040f5b80f7c80f3f00f1a40f6180f7680f3780f5940f3300f5d00f3d80f5400f1200f3f00f4080f4c80f2e80f3180f4bc0f21c0f5940f4500f3d80f2f40f2d00f00c0f2e80f06c0f30c0f4140f4a40f0840f2100f0240f3a80f21c0f1b00ee8c0f3180f3840f1740f0000ef580f1800f0840f0900f2ac0f2ac0f1c80efd00edcc0eea40efa00f21c0f1b00f0c00f1740eec80f2c40f0a80f1200eea40ee980ee680ed600ef580efdc0f1680ef280f0840f1c80ec400ef1c0efe80edc00ed480ecc40ee2c0edb40ed300ee140ecf40ec7c0ed840ec940ecdc0f0000eaa80eeb00ed3c0ed240eb980ebbc0eb380eae40eb200ed780ef340ef040ec280ed180ed180ea9c0e8a40ebe00ebe00ea0c0ecc40eb200eba40ed480eae40e7900eb740eacc0e9580eae40e85c0e9dc0eac00e70c0e9a00eb740e9dc0e8a40e8440e8800e76c0e8080ec1c0e9340e8c80e8ec0e9b80e8e00e8440eaa80e91c0eb980ea780e8800ea300e7840e6940e7e40e8080e82c0e8740e7180e4d80e5a40e7600e6340e5200e8440e7300e5f80e7fc0e4480e7300e7f00e4780e58c0e7180e5800e7fc0e55c0e3940e6d00e1cc0e2d40e7900e4240e7780e8740e4240e3640e3580e3400e3580e1480e5140e2b00e4c00e2080e2380e4780e2440e10c0e4c00e4240e2c80e1f00e3400e1180e28c0e0b80e2d40e1480e1300df2c0e2d40e2d40e2140e0580e4540e19c0e2500df140e2800e2ec0dfa40e1240e2500df440e0d0
    x9 553 ?_ ?_
  · decide +kernel
  let x10 : ℕ :=
    x9 * 0xd6b922b15f219f259d2e0361f76609d916e7927be430f01c38f5f6845ff5bf12cceaa2fe863b40cc9299f389686f6801fc1001cdb4e6c08f5ad2fd2226a00f5c570cd2689db05813efdce8c13b1b4630235c609bd1149b7b5b8c9f1040efe06b802ad1af3ff226ac521aeef36521f040151bcb76f282a20ee06915911a0df7df5ddfb46e873d799cd9d3ed73ad86ce9a1aff2fff660d33334e1ba26b59218e56679bbade05c4ae29832d6df5fd553899baa1b4003a116b3b541b47666f487cfc18c83b0c062a245566e982972730ca7b0bca5f70258f12344186988709e656e21c7833677afbb6be145eb37716208010e2f94c364657a62bfa1cb217d07d2596c1e2ac0c55422d3581e0a14f4df45972a1065977d6810137fa7417e263280217893e18c255a1a1a0f8f8c3e9c61e293c0f99dd59ea12d14432ee86db05ce44bb861ce138f363936dc78ea1b78cc17f310b5e1ef36fcdf46687906b46a39ca97ff18ab7878df3faded11dd16a7ac80282402d2d7774c29b1ef1cb2076c053a947de0d6aa723a93bfdc4a213053b279c884c7e88ca3bda7f6a57d860aa92926a88c2c70cffeefc395e4dc57b5d6be208fb16f581854ed45e8e5d7cf2a2eefd6d6404992050ddb102df9124dd54d54a1d111786fff6ced15ceb985f3cd6b952d89e33ae550afd7c694cadd40dfc9c6d198de592e5c6e6024b709aa97afa60b51a8213990e21957160bca32c440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 13) (by decide : 13 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 14 320 x9
    0x11fa011fd011f04120241222811fe81206c11e9811ff411eb011ce811d7811ee011f3411e2c11d9011ed411d001215c11d5411c3411de411e3811bc811da811c8811e8011dfc11c101200011eb011b8c11ee011b2011aa811bbc11c7011ca0119f411f88119e811c1c11bd411c0411a4811c1c1190411c7c11d2411c1011c2811bbc119e81198811a84119e8119a01188011964119c411a00118b011c4c119941197011b6811808117fc1172411658119101197c11a001179c1191011ac01180811a24115f81183811cf41167c1170c118c811880116ac1199411754116d01161c117c011538117481153811544117e4115201155c11574116881155c1167c115f8115801167c1176c11550114e4114c0117d81150811508115d4112e011514115ec11310113e811190116701155011244111e41134c1169411508115a4112681131011418113d011310110b8110c41116c111d8110d0113401131c1107c110d0111fc110dc112c8114c01110c1122c1128010ed81109410e9c10ecc111fc10fbc110c411064111d811298111b410f2010dac10f2010ce010f0810e9010ef010e60110d010e5410e3c10f14110101104c10de810f081101010cd41108810e8410f1410c381105810d7010f4410e1810c4410cc810d1010cf810ba810c7410ad010d0410c1410bfc10c3810c6810bd810cc810b9010c6810aa010b6c10d3410bc010b9c109c810d3410cd410914109c810a3410bf010be410b4810b0c10cec10a4c10a40108a8109d4106bc1099810914107e810b3c108c010b6c10a101095c107ac107a010c3810af410890106e010788109c8107dc108fc108d810914109ec1086c10860106a410854108d810614107c4108a8105901046410830107dc10788103bc1056c10104106e010530103c810524104f4102cc107d0101f4107a010380106441076410314103441029c1027810518103f8105a8104e81062c1045810398103c8104100ff54102241022410338103f8100681038c104641029c1044c102e4103d4105601033810560103bc104e80ffcc102fc0ff840ff6c1015810098101c410470100ec1002c10170100b00ff780ff6c0ffe4102d8100380ff3c10344
    x10 233 ?_ ?_
  · decide +kernel
  let x11 : ℕ :=
    x10 * 0x1c7d725a9c9221e478b31db26e04ddaf53519c2714e9e588b8f6b61db56fe20076c431894006db515f6d0d128a2d807c5d8dc6f1740edb474149a47204127c1bf455cb4ecdc45478e86e728f3e12dc18bf1ce1f278a6e0088ab6062531cc4bc68d9a43effce2dbd740502cdb806dd94a3f88dd685ce2c10b33051368df32b129ba89e7fa453df7890d6effaedbf65b6386d556b26a1b383698a27e4ec79ad272f0ff3406037ca5e4b4374957cc5c62208a66208c457c7fc0e9369a0a3e5c2654a1f9d9f022df575c7727f694568d17e7bbe036df7b93daf0d75f364e665b0ba20c39ebf0da479be655cab3e33927ddea50d0c33913643f3b10bdcd8c80dbbfcef8eff88c8636b3ca00e720a8f87aab3beb998740d1a225d72f635b2ae3b4ccb82059053c2212bcee873ee012519d035e7356a68ae3aa34ac8fe96122d2a2200a6f22bf2321ad40ffa99e25f373b45f4fb2ab811f1390d2a13820f124d6a8f91df45cc109ee5b1b9a5afff158f149b66d5b80d8ceff893ec537062c4bc6a724eb2a58efa250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 13) (by decide : 13 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 14 233 x10
    0x1395c138f013878134641389013308133ec13650134c413644135e4135d81332c132f01344c13ac4133501353c13500136a4134101362c133bc136bc132c0133141338c1349413488132f01350c13440132f01314c13560135fc132b41323c133f8130ec13428132a8131a0134581317c134041323c132b41302c133141329c1324812eb813260133a41306813584130081324812df81311c132fc133c8132cc1341012f9013110131e812ed012fc0131dc1321812d44131641302012eac12e401309812ef41311c12fe412dd41327812f6c12e7c12dec12ca812da412d5c12c9c12abc12ffc12df812ec412f6012c0c12b04129fc12ccc12ec412cfc12a9812bd012d0812d8c129e412bc412ca812d1412d2c12a7412b4c12e7c12cc012e5812bb812ae012cf012be812a4412c3c12af81284012b1c12d1412a2012b1012ab012c6c129f012a0812bc412e0412c54126cc12b34129fc129c012a38126cc12aec1290012a141272c12d1412cb412ad4127ec12930128d012c0c1299c125ac128d012a2c1272c124e012618127441278c125b812738127b01269c128a0125b812648128101270812504124ec12684125e81269c126f01239012528124a41254c12474125d0126d81248c1258812438123fc12618123a81263c12450122e81249812330122ac12228124b01250412414122b8125401245c12618122dc1269012414121b0123c01240812390121381260c1225812258120a812210120481225811fa011ee01230c11ee01215c11e5c1203011fe8122b811e5c11f0411fac123a81226411ef812078
    x11 0 ?_ ?_
  · decide +kernel
  exact trivial_path _ _

-- A verified 2408-step path. Each checkpoint multiplies the previous endpoint
-- by the product of the multipliers packed immediately below it.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem survives_15 :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ i < 2408, 2 ≤ digitSum 15 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 15 (a (i + 1)) := by
  let x1 : ℕ :=
    0x40d1b2a1d76f7a7625cfa6b2d95682b4a9a88148e0471c13dc84abb3a747667d06fe1b4c5439c027b85845aa137078ab94bbba157f09eb216b6953c2084065044a42443e839dc34a43f6045ed5247fd4801861eb20312bc06abb757954c99817028531ac8f164b3984e9f2a85f1fb7ebd90c4346335c08f1f69a8278e6dad50dfc1f28e8169a4c6954ceda1d8bcb2f75942700559689e8d42809cc671829d5a18e874ada7385eb972fb3b8aa78b5361e53b2ac9db21d262c07de97dfa6454853ea652ac46c905f8231158d1ffc0b4c860c464c103bbd47bde743721b92a5287d1ad7953fe217d368d1d40468152a6bc924e15c9dae8fbbcbdb02e176149e5eee3249dc6233f6055b65aef15133b5a632d85cdbd31b42205cae4aa5c500a88d0f6f95d4764c83860b0746606ab6d2f3779a4c898026c8cdce30e772c773742daea687a44722c7be37fe4cf257d59d6ab63cfeb34c151fbb142b167ff050bced76454449085f17b68ee72d3a40a76a8ae103c2ed3586c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 15) (by decide : 15 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 10 340 1
    0x016c001792017ae0175a01714015e0017ae016ea01714016ce016960166c015ee016ce0162601634015fc01500015a80150e0165e014e4015e0015d201570015700152a015380153801474014d6014c80148201474014040144a01458014900149001340014ac0142001466013da0140401458012fa01340012de013400134001308012c2013080120c013160133201308012c201316011e201228011e201236011fe011e2012600113a011aa011f00113a01156011b801180011aa010d80118e010f400fce010d801068010bc010d8010300102200fdc010a0010ae01030010220105a00fb200ff800eee0101400f3400fa400f960101400ee000ec400f7a00f6c00eee00f8800ed200e9a00f0a00f3400ee000e4600e2a00e8c00e4600dc800e3800e0e00e3800d3c00dd600e6200dd600dac00dc800d7400d4a00d8200d6600d0400ce800cda00d4a00d9000c9400d0400c9400c7800d5800d2000cb000cda00c7800c1600bd000c7800bc200bd000bec00c5c00b5200b9800b7c00b6000b1a00b8a00b5200bde00b8a00b4400aaa00ab800af000a8e00a8e00af000a7200a3a00a1e00a5600ac6009ae00ae2009e60090600968009ae00a480097600a480093e009d8009840094c008ce008ea00914008ea008ea008b2008f8009220087a008500088800850007fc008420080a0087a008420085000762007fc008260077e007c40075400700007b6007ee006d60078c007540071c00746006ac007700070e0077e0060400690006e400690006ac00620006820063c00620005be006040063c005860064a0062e005f60055c0056a00604005be00524005400054e005860050800532004b4004a6004c2004fa00540004c2004ec00444004b4003d400444004a60048a0041a003e2003d40040c0040c003aa003f0003d40039c003e20038e003560039c003560032c00348003d4003560033a0032c003100030200302002e60031e00310002bc00284002ca0029200222002920023e002300023e001ea00206001ce0022200214001ea001a4001a4001c0001dc001b2001b2001a40015e0017a00142001420015e00142001340016c000ee001420010a000fc000e0000e0000d2000d2000e0000b6000a8000700007e00070000620006200054000540005400038000380001600024000080000800008
    x1 2068 ?_ ?_
  · decide +kernel
  let x2 : ℕ :=
    x1 * 0xaee33fca74d084debb7a28f77f9fb0807220efcfb9883a29a7dddcb425b0f8848cb2f9dda4201437fa314a3cd7f6917cecdccf7b40144d440a798cc7fbe2a6113d2baaa4c699071ffe8a83acf49a6f3f312f5bb093b87b4fb80b7790b9f9afc85fdd5c552165fad832a073136fae0e326113d9e6dece652f3c553422a94fa5b85231392904300fda6378600ffef37fb9c8ee40ada8509a951aaed2e56c7148b04fd3a0ab57752b9e7aed1980c17ca1727611ec6dff3999e854b004824ba1b2cc0e4e78931854e4780aad46948f7ae92c4612074e92192ebdc69af04adc41691736774c78dd47990b45f59a1d0413e2fd752c41adbb27482379ae160b98ffc21944db2c4b7ca82aceb915dc4d7b0b963c46a208d80ef5cf731d5408a4d254f802a03b3bda79800737be51fdea1944b364bcc96b381bf4459298e0c90f4bf6e5199b2ff783f0b05e5cb5773f3310e223fcf046324df766939e7c3e56d83cf9d0d9fef9dc2cf434cde281dc033e2e369b2ef971c382940e7de964a24c8d8f4d2436f44f3c4d408514860abbe39fa67bc0f0bd2815b9a43e5782a0f070d1ab3385ec1d7d205941573aa0dac5c90cbd80ed56529c474d3e3df84d9e6240ded0085b01788b43b3798bd2cf0d70dac7705646d8adb70f610047717c326bc0d01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 15) (by decide : 15 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 12 340 x1
    0x033bc03368033680351a03472033e60341003306034d4033ca033f4033a003330032ea0348e033a0031460321803154032a40320a031d20326c03162032a4032c00321803218030f20318c031e003154031380322602fbe0310e03170031620307402fcc03146030f20318c031a80300402fcc030f202fb00311c030e40319a02fa202f40030040303c02f5c02e3602d8e02fcc02f6a030ba02eb402e1a02ec202e1a02e7c0301202e4402d9c02e0c02df002dfe02e1a02d0202e2802dc602de202c2202d3a02e5202d2c02c8402bdc02c9202c3002db802cf402bc002c3e02c3e02ac402ce602b5002c3e02b3402ab602b8802bf802c5a02b6c02c0602ba402b1802ac402a8c02a0e02b3402b5002ac402a38029e40297402a0e028f602982029ac02a5402a54028cc02b340296602b5e029580293c0282402886027520293c0292e02886028cc0285c028da028cc0280802832028320276e0284e027fa028b0027de027440271a026d40261e0276002736028400283202736026aa0268e026d4026aa026aa026aa025ae02610025e6025ae0268e0262c0250602522025ae02522024ea024dc025f4024ce025300254c024f8024c0024dc024c0023ee023c4023a8024260253e023b6023700246c0245002370024dc022d60229e0232a0241802362023d20238c0240a022d6022ac022f2021e80225802194022ac0224a02282022040222e021f6023460223c0215c021da021860209802116021320200c02220022200209801f3a02116021b002140020de0201a01f9c020de020c20200c0206e01faa01f560200c01fb801f6401f4801f8e020d001f8001e7601f5601ee601eca01f5601f4801d6c01ebc01eca01e9201e3e01dea01e5a01e4c01e1401da401d9601d5001d5e01db201d5e01e5a01d4201e3e01ce001dea01cc401d3401d8801c9a01d6c01cfc01c2a01ca801cee01c3801c1c01c7e01c0001b2e01b2e01a7801cb601b5801b2001b4a01b3c01c2a01bf201aa201a0801b9001b3c019de01a8601a5c01a4001a5c01af601a08019fa01a16019fa019fa019ec0194401a24019de019fa019fa01a2401ada01952019520188001a78018c6019600190c0191a019980192801928018480183a018e2018f00181001864017ae0183a01784018100181001802016a40167a016ea0170601722
    x2 1728 ?_ ?_
  · decide +kernel
  let x3 : ℕ :=
    x2 * 0x10a500e41f44af73b262dff5e08271d63096fc2e23338b3c648a84373861e1088133e7123d68b6059962015bd1c152021e2f10540b2e1be8247e986125a82832550b6617fa0e79de64a8803b7099e29460f6a3dbdd2a706f8706aa778b562d3e6c58062c2a4aca279cec3df6b81f52d8a9c9cea5b52158df12c626c69fcd3f7d914ad1f27c9afebb0b20a1629de304d0d7c5d28dffc6aa0e30d1cec87ed185381d616772640cd0f56b250ab5e9f568458ba6a70a3337f24023e6db656961e5db3115f43edff49846ea6f1bbc882f28a0d6db55b8ac6ebb9fb8a846ae4a355232b24801fd7de9e8c7e02fb8a34ace9086fc81868b976b212e327960cbe9708a761b508803979cf41af7c813be320ac3cb21ab360da2e9f980c36ae929739d86356f97f7588efc825d736ba55e2e2a845e6fcf804f70054b800e987746c7f1ccd120666d065694e719eb0b1a01480484865c5a0f9bc12147febda1bc61f85da4df82b8ac316d0fac9b07239410886033178332ddcada8a43a1e6cd4cd4b3c2c58941f91a4c7119fa0b5dcd370bfb57b92b71c18748f78cad49827fe3e94bf296e9b65e61e45ab2cc2f39fb4caa2e6d6059191529cdc81cb44d82d3c344504e222af759fcde1a750b7021f0afc1f9c89e74a29514155a43fc285450cb8238c65cf8170320fb69fc5a83dc3ef944a53e6dd05bbbf125ac5c085083cbd1a353df78e25f0a45fa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 15) (by decide : 15 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 12 340 x2
    0x0539e0549a053f20524e0521605320052400525c051ec050c6052a20519805320052da05374050f00514405240050b80511a05048052be05136050f0051520503a050d404fa00518a04e42050560502c04f1404f9204e7a050c604f2204f5a04f060509c050fe04f8404fae04fae04eea0505604f4c04ec004d4604e8804e3404e5e04fbc04cac04d4604ff404e0a04d9a04edc04f3e04c9e04ce404e6c04d2a04dd204eea04d6204d8c04db604c2004c4a04cc804bf604c3c04dee04d4604b3204d6204cac04b5c04cc804ba204bb004a9804d2a04b6a04bb004afa04b0804a5204b7804a98049d404ba204ba204ade04b2404afa048a004a8a049c604a5204980048ca049800491e048e6049b804a5204aec0485a049e2049aa04a280484c0484c04a0c0485a0486804902048bc047b20467e0485a048a00492c04830047b2047dc047b204884047b20480604814047a4047b20462a04750045e40476c045ac04788045c8046e00460e046380476c0454a04520045900461c0461c0445c0453c045c8044f6045f2044e8043fa0440804734042fe0453c04486044a204408044be042b80421e042c6044080421e04486043d0041f4043d00429c04328040f8044080422c0428e042720421e0426404344042800421e041a0042640422c041ca03fb6041f4041680413e040f803f5403fee040b20414c040a4040b20407a0418403ffc0400a03f460413e040dc03e7403ffc040b203fc40421003f620404203f2a03fc403f5403ef203ef203f3803fc403ed603eba03f2a03d8603e2e03dcc03e8203df603f0e03e1203f0003c1a03e7403ec803e8203ca603e8203d2403d4003d3203cfa03cfa03d9403ca603c5203cc203c2803cde03c2803c2803c7c03bfe03cec03b7203c5203bc603b3a03b7203c9803b2c03a1403bfe03c0c03af4039b2039ce0396c03abc03b3a03942039ce03a3e039b20398803a760398803926039b20398803a22039dc039ea038ee039500399603854038c40382a03854038c4039260387e0379e038a8037d603774039340380e037d60379e036e8037d60381c037d60372e03608037d6036e8037200345603678038000366a037820366a037e403552036e8035de0352803640035fa034f0035c20357c035ec03464035d0035d00364e033bc03472034480349c034e203448
    x3 1388 ?_ ?_
  · decide +kernel
  let x4 : ℕ :=
    x3 * 0xb539dd5c492021df91e4522b7ac83fcd5d949330d31cf2394e6aaa72ecb5d9239afe202651b4dcc3e7e2495cade6c1bcc930c2b86bf05e1d93ac856709e549a9c537807ce1a43c114028db1649cd9cdcbce1afea83972f2e76c771a2cec434a158e8e782e7d3888f289c67c9513a93e8d4d12f7b50167c33bed70da765e4ba42cd208b7d711aa7377d1bf3b7e7086299248c703ceafbef41764c7fae6816417ac6bdf08a448b7f17352a76839eab8f403e3a9f64500623f21aeae79d72c8063d88f85af7d7dfff0d188f346cb4efa88fa2960bab82fb86eb200e040f18ef2e09da14be3093e60b658ea285c99396027656745e27589fdd9b9ea3922978474836db5765838e3f5aeb69b0fa8316b4417793bda04ad7a40f822846f9ddb4ca35c1b7c575057457349bb4a8e83b1b5927d8bf7515c185555d23cfc1ee0c5635ce0ce24a30598775345ac7196a69fd295c4ffa1b71e50a82c91a447faae0dd927aef8b2a7f86322e0a98ba55bc591d50bfb23737aa4a20f10f17db48a5692c338344752c5d7e89da731336206d21f1675d4411a9630485a7ea08bb218cf0c394ee58c8184b76afb94e697e95bc5a5196e31dbf9603471a33082573606a8745f4614e0cb17592fede84574f19e9c8bbf10f9b53109620b35e1940656d254ffc6cc3880e348b1080da655f0389539639d79a2550a9da11c3cbcdeb4cd8ab67577c522bd82612e480377d62efd5bef80af279070a51cac8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 15) (by decide : 15 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 13 340 x3
    0x073b807444074d00741a0722207222073b80742807452072e607372071dc07222071f8071f807348071ce0732c07222071b20732c071f807372071ce071f8070ee0718806fac0716c06f6607070072ae070a806fd60708c070c4072300703806eb006fd606f66072e60717a06ebe0707e06f1206e780702a06dec06fba06f2006eda070b606f1206ebe06f3c06e0806eda06e4e06e4e06f9006dc206ce206cfe06d1a06d3606c8006d3606d3606e2406e7806b0606dfa06d9806cfe06c8006cc606d1a06cfe06c1006d0c06b1406dd00698c06cc606cf006c5606c2c06bd806b7606c8006b840689006c4806b3006ac006b6806a6c069fc06b8406bbc069ee069ee069fc06bae068f20698c069fc068ac069ee06820069a806ba0069d2068e4067940683c0689e069b606a8806a880683c06a42068e406724066ec06740067e8067b0068e40660c06652066de06660064e6066de06636065f00668a063ea064d806636066d0066fa066b4065fe06786065e206564065c60643e0650206778065f00668a06510064a00630a0644c0638806580063ea064e60621c06502064f4063a40652c063420651e064f4063c0063960645a063c0061ba062c40627e0620e064140637a064140637a06246062e0062a8060f605fb4062e00627006112061200619e061ba062380604e061c806190061120607806094060da0609406262060320628c060f606174061ac0606a0604e05f6006040060b005fc2060da05fde061040604e05f4405f6005de605f1a05fec05f6e05efe05df405f6005f6005f1a05e9c05e1005da005d6805eb805d7605e7205d3e05cc005dbc05ba805cea05c5005ef005e9c05b5405b7e05cdc05c9605d5a05c5e05cdc05bee05b6205aac05b8c05c5e05a9005aba05cdc05ae405a5805aba05a2e059780597805a58059da05a740591605978059cc05a3c059a205b2a0573a0584405b00058fa05a1205860058280579c058980581a05916058b4059a205828059cc05978057fe059a2057aa05684056e60564c056ca056840565a0584405780055a4055f8057aa056220573a05860057480557a056060572c05606053f2056e605676055c0054ee05446052f6054a8054e005692054fc054b605676054fc053e405470052b00532e054a805438054ee053e405286053f20521605224053ac
    x4 1048 ?_ ?_
  · decide +kernel
  let x5 : ℕ :=
    x4 * 0x178e349ffde6340bb878b990ae351554ea5361f6de51c20fabc4d1a4f2d678b3b2a3dd9842c2a9cda6938d0b6cc68e670a050e725a3501c256ad51a1fb98c2963aa13e79da4ce13c24745a3c99d5534a91b53be90e440dbc9e5b28ccf056d546776e172e0849044e78e906680edd1c5e433b3d9dca166115b0ff9b0f83b4fed3e8d96cd5b141caeca6e241d3f3ed4d53631d8b5e64b23aeb31d628a4e2bf55975c3c9a54ead8727ba863e71dd3c7f8c1783069315b21cb518a0fabcbd93e0254f8e39540c83a5fc6905370a6f45403646fc79746aeb7c877c9822665eff568ce96ca93fe33830947aebb667eb043480fbfc9ae7d936273008e3dcb40e0decaf1f2b5a3d1db30dcd619acd3aa89effe72be821ac60396e32cd15a21e85132d89256d558d78b41ced45cc710f999b7fc65e762d15c744bf7edab201193e2010874d6c3f76fc51eb215fee6f3dc8d33c5bd57c441774a41f60a1fc5d3a5a8f17e6be418e50cdb6584df971c352b40b8d33ff370b3d12771ac3ed11eb80bc09584c815b9aff25ab22da21167ce76059ea974d8fb28ea9ba26d4a95737cd5546e283a72d5ac62da9c98b649628a1c340f0a5af5bf9b810b4b8cf2b1d889d336e760cdb01a8e9ecae54d10e83381ca59d9ab251218a1a71225c6c7d1e142b164d51beb6311787c7c89c0635dd4d43a9cd49e026d8bfe7a70ac70fa32d2d7352d071383f4fc28a7825915bd7ae70c1e657b204203f32ea021e775ff90bab0995e121624a5ae9b7520c39b01e0951740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 15) (by decide : 15 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 13 340 x4
    0x0969c095a0094340953e095f4095060939a0968e09576094a4092d6094c00945e094420939a093fc09274093e009672090d0092d609290093c40938c09418091da091080943409204093e00914e09108091b00926609258092740923c09044093e008f80091be0922e091240922e090de091e8090360920408fc609036091b008fc60920408f56090600900c092820903608e4c08fd40909808ed8090ec08f6408f1008db208eca08ee608e4c08e2208e9208ea008f3a08dce08dce08eae08e5a08d7a08f5608d8808da408f1e08ddc08c1c08e4c08bac08d0a08ada08c5408e5a08bc808b9e08a4e08b9008bba0896e08d1808a6a08bc808e22089c208a4e08b9e08a3208bc808ab008b5808ada08b4a08a1608af608a32089d008c0008ada089de0897c0890c0888e089600881e089a608a4e088800882c088b8087ae088e2087d80890c08722088560886408848088640896e089a6087d80875a0874c08848084e4089280865e086b2088720875a085c40844a087d8084ac08650087060866c085a80865e082b4086ea086a40866c0835c086180865e0851c0859a0857e0857e0875a083e8085c4085b6084f2084ac083940849e083a2082600849e082d00859a08404083160852a083780825208340084f20828a082de082a6082440826e0849e082ec0842e08236082600828a0804c081d4080840811e08252082c2081e2080e6081640804c082600808407fea080d8080060819c080ca07ed2080ae07fdc0808407f500808407e8c07ee007efc07e380807607d7407f3407ff807eb60810207e6207d6607e8c07cbe07e6207ea807d9007dd607dac07e9a07ea807ca207cbe07e5407cf607c1607b6e07dc807d7407e9a07f18079bc07c2407d1207e3807b1a07c9407d2007b5207cda07aaa07c9407b7c07cda07a2c079d807b9807a10079140789607c6a079bc07c2407a8007a6407a1e07afe07a7207bde078ce078c007afe0769e07afe079ae0783407834078f8079bc078c007888077b6079f407b1a07834077e007a020772a07690077380777007674077fc078960786c07a02076ba07826078b20786c07658077e0078880764a07658076f20762e0756a0754e0752407746073e2073b80765807682075be076c8075a20751607540075da07532076740750807460074de07460073e20738e
    x5 708 ?_ ?_
  · decide +kernel
  let x6 : ℕ :=
    x5 * 0x23a198570700fe1414dbd1573da1554de936442c81062e60bd4649b5aeb61a7fad0dbabedcd7f93df123655a35270ea369a4f5d893c059028fadef8df22d56e9fe388c3d5146f96bef29ed96b150c73265427b2f2e6f53ec873f1491897c842ca17f7e31189360493ae8ee8c80c80ad41b08c748560ac641a55f6227c0697de0b9cc4dc32cc2af7afefbddb02ec7ef395fa1c8537816ea24b1fc4813956a47734e05b041c761179f325bcd0eed7907114a1749554cc8f98c5bec046dc83a2b43ed5bcfe84ec71d8e734ec3a34286b32888447dfe1e53c21937a9e9c3167239b90cbc6e6fe999a12e0ffa8da027498c1467011511a7714648d473bfb36c1b681f05f7c683d4f6c66a21e5cd01e026124e88b0735f7796570238b9f1f8cc6db8cbeae435e74c1ed852c5616459d56014eaa7bec1e629f8f746295de90fa41ff6696ca3b6eb90c210b2f06ddc143d5e462db6e29a2536889c5dd34a8691dacb7e63658836dc9e58e2b65bdf966845542e00b472d813bb5c8b488980e4055ff267ea5f3ae6145c19a5f7af8c9835b491aaf0db34a6f0f71249de1f2d4aeeec9fba851800998dfd48ea9d2842e4120e7663c3e2505c61cf87ae44f5e09dbdc71afe5f3883223a80585645903dadffbe3123fa0a36680c856cfcd201ffda983d9f7e6ef0f3bbdf88a44f09dd2709ff0adab7d6d6bf85dc993ef969d3e931ea5edde2184a8d4cf71887c9f6169b73945a6fe2536a8cfe204e6ce2e7bfee8a69b08cb5f1d3e05cac89351b89ced1d98d7871280bdbc47c74dc14d3686317380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 15) (by decide : 15 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 13 340 x5
    0x0b8680ba600b9100b8f40b8300b6d20b83e0b61c0b3d00b69a0ba1a0b7a40b7880b6700b62a0b76c0b3ec0b61c0b3440b53c0b5ac0b7c00b7880b7340b5820b38a0b30c0b6ee0b4940b46a0b5580b6fc0b2e20b5c80b3c20b7ce0b4b00b61c0b2b80b5580b4cc0b4e80b2aa0b69a0b5200b4160b4a20b45c0b4780b36e0b2fe0b30c0b6fc0b4240b36e0b1d80b2aa0b31a0afee0b37c0b2d40b2f00b0340b29c0b28e0b3440afe00b2aa0b0180b05e0b0dc0b1060b0260af700b2720b0ea0af9a0b0260af9a0b3360b3c20b0c00b0f80b0260b1220b1d80af8c0aed60af620af700ae9e0af620afb60afee0ae200adb00ae4a0b0420ae040ac280adcc0aee40ab720aee40ac520ab640af2a0adda0ab8e0b0b20aaf40ae040adda0ac1a0acde0aa760ad6a0abfe0aa840abc60ab1e0abfe0a8e00aa840aa060ab1e0ab800ab800aaca0aa840aa920aaa00a9f80ab1e0a8fc0aa920a9dc0a7d60aa920a9dc0aaa00a8d20ac520ab1e0a8460a74a0a8c40a95e0aa220a9340a8700ab480aa300aa140a6320a9c00a6f60a7740a58a0a74a0a50c0a6860a87e0a6320a8620a8d20a7c80a5360a7820a8000a6860a6080a9500a3300a7660a4f00a4800a5fa0a5600a4c60a66a0a49c0a7660a4560a8460a3760a43a0a2a40a5ec0a2c00a7040a3ae0a5c20a3140a5600a2c00a2ce0a5a60a49c0a3920a2960a3e60a58a0a57c0a5600a27a0a45609ff60a48e0a48e0a3760a0200a1460a1620a3ae0a1e00a12a0a27a0a1a80a10e0a0200a19a0a18c0a27a09efa09d100a1620a1540a1620a3060a1d20a1000a12a0a16209d640a25009eb409ea609e6009df00a1b609f3209ed009bea09d4809df009d8e0a0e40a13809d3a09c3e09e6009f2409b4209efa0a0d609dfe09e1a09d5609c6809d5609b6c09e9809d6409d1e09d3a09a7e09bdc09bce09d2c09cca09aee09c4c09b7a09b5e09b5e09b4209ba409d1e0a00409d3a09c6809bea098be09b7a09cf409cae09c7609cbc09a380982409a1c09b0a0992e0994a09a5409a9a099ba09bf809afc09a46097b409a1c098b0099c8099ac09a46098a20985c09a9a097b4098940981609958099d6099120978a098be097b4098f60968e0969c095300983209656096fe09760094ea0969c096e209568097c20953e096f0094ce095ca094ea09672095ae096aa
    x6 368 ?_ ?_
  · decide +kernel
  let x7 : ℕ :=
    x6 * 0x5bb329fea00a02d56e0c7b5dd9abaa6dd7b439e68c338cd5ec90936a42e28f0fdb4f2e6ed480ce28205daed39971406b686bc0d2e41525bc1d332529d7533dea3deaeb7a7bdaee9852396a5722fa2dcf4ee620990aa2ca976a081f5f195bf3a468e0d3ac71e43402fc21a4f823d72138d5c2182dfb5659e176e9cd587ccc8a209c40db02e988d7f6bf9dcc110c7bddff121122159623556203221483e583ac4b85d8e3ae6d902f72735fe39990a39a7509fa7647cdec2523f8272f7c66d4d76c24740b1b96c88e8b910610e676d73952a6d367c3ec97101f887385df752428c0f7e90df1f393d880490f6520261e03c8f0ea9d8200642e5eb9d7e35fbddbb0505835e3e65980b6a2dcabef3154c5f352152099357be85a20713fe48f4ba09cbe353d0e910f56cccaac90c21d79955b1943f2f9be4a27ec0752adc177b78a1064d07c42959093ee62073d5cebb15f29f1686685ef0f06651b39b670526b7663eb0baa9ea14904296f24d7846be8b3ec08aa4a8ed51e72807415b393a5c79e5e1e547416f8a412a5cea4e248093a160a95bfeedbdb8febcdcec6c828727f0be8109fc92a914f00e79b2a8f2d46e1f188cfda82eca5b72cde2b0a3889e44653690df336160a364c4f5b357bb0ca60c6da3e036752e30af4471b1fa8527ec977072e950306420496aa31b8836cade2e79c4f30e98f7334004da017b93500fa5b5bbb13c935ca4e841e50f9a2d9e638c2d74d6f1b2e9d765fbde806a1f1a1c4cb1331c02369f50f7f20ec840080c74f12cf0d750c65e885af0476901f9225d7b2a911ad8d26302b78ffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 15) (by decide : 15 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 14 340 x6
    0x0dcaa0db3e0db760dbf40d8d60da340dc3a0dac00db4c0d9e00de080d89e0da880d98c0da880d8e40d91c0dce20da260d99a0d7080db760d7cc0db140d8120dc2c0d8580dac00d7da0d7e80d7080d8d60d9700d9ee0d7320d7be0d7240d9460d6980d61a0d4760d97e0d5b80d76a0d7cc0d7080d5fe0d7860d5100d92a0d2e00d75c0d4f40d5aa0d4e60d3f80d6d00d6980d8040d2540d7080d4ae0d7400d4bc0d5aa0d3dc0d30a0d7be0d4a00d3f80d6440d5e20d3ea0d3c00d44c0d3f80d4f40d4760d4f40d27e0d4300d3500d21c0d5020d0a20d2fc0d58e0d2b60d1f20cfc20d3340d1120d1f20d1900d3f80d0cc0d3500d0cc0cfb40d1660d13c0d21c0d0a20d35e0cd220d04e0d0f60cf520d0240d0940d1ba0d0a20cfc20ccce0cf1a0d0240cffa0d0780ce1e0cf280cd760ce800cf520cefe0ceaa0ceb80d0b00cb8c0cf6e0cd840cd680cd060cb7e0ce9c0d0f60cb1c0cc7a0cbfc0cc420ce020cf520cfa60cb0e0cbfc0caba0ccc00caac0cb2a0c9080ccea0cc260cac80cc340ca3c0ca3c0cad60caac0cbb60ca900c7e20cb700caf20cbe00cac80caba0ca040c7f00c9e80c86e0cbe00ca3c0c73a0ca9e0c9320c9f60c7020c7d40c7d40c8a60c8600c7c60c8fa0c6e60c57a0c6760c8de0ca3c0c6ca0ca820c5180c6d80c7c60c7aa0c80c0c8a60c7c60c87c0c4c40c6140c7aa0c7f00c4c40c6920c81a0c5b20c7aa0c4ee0c6140c5340c4540c5c00c48c0c7c60c49a0c4540c3c80c2860c4380c3820c5f80c4a80c33c0c5ce0c3580c1440c5960c24e0c5b20c4620c3120c2320c3d60c40e0c1440c1360c2860c08e0c41c0c2320c0560bf300c32e0c2f60c0720c3660c0b80c5180c1fa0c08e0c1980bf300c24e0c17c0c1600c11a0c1280bfbc0c01e0c08e0bf220c2b00bdfc0bf220bff40bfae0beb20c03a0bf140c0720bf4c0c0020bc4a0bfa00bd000bf840bfae0bece0c1de0c0100bd7e0bc740bcac0bcc80be960bece0bfa00bcc80bba20bf4c0bd380bdb60beea0be260bc9e0be5e0bc120bcac0bc040bc660bcf20ba520bde00ba0c0bd620b9aa0bb6a0bbe80bc3c0bb5c0bcd60bba20bb400bbcc0bc120bb780b98e0bbcc0bade0ba600b8ca0b98e0b7a40bb320b91e0bb780ba1a0b8680b92c0b9640b5ac0b9fe0b6e00b9020b7340ba6e0b7880b7f80b84c0b8920b884
    x7 28 ?_ ?_
  · decide +kernel
  let x8 : ℕ :=
    x7 * 0x3f29ce842a6792cbd74d19b28608f5e652121b07892958a011e5b525caa362f0c7fa7dbb0f9fb0ac9509a810bb29d9897c0e00000000000
  refine prepend_block (by decide : 1 < 15) (by decide : 15 ^ 3 ≤ 4096)
    (by decide : 4096 = 2 ^ 12) 14 28 x7
    0x0dc8e0de5c0dc720de240ddde0dbae0dc8e0de320df200da420dd1a0dace0dcaa0dc100db060dcfe0dd7c0dc020dc2c0e0460d8e40ddb40d83c0ddfa0dadc0db5a0dd280ddfa
    x8 0 ?_ ?_
  · decide +kernel
  exact trivial_path _ _

-- A verified 10615-step path. Each checkpoint multiplies the previous endpoint
-- by the product of the multipliers packed immediately below it.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem survives_16 :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ i < 10615, 2 ≤ digitSum 16 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 16 (a (i + 1)) := by
  let x1 : ℕ :=
    0xd9477770d3fe63e274be1a646eb04d0d8b6551657fdaddaee95b13b39627389ce4f093c5a2adb28cf4c2a08b7f26da2e8b33fe5e5d75a3466a20ab375248337bc0fc8deb0cc0cd6c1cfbacb449db83af2a61d7bfd9166623ddbd8dc530e75b23a061d98405a8aa730edc74d612177b4cfb75c87ba125d286f75969a6e823ecd60a7b506a92510efe026c02ff8f27e89ab5332527ae2fe5d8e07940bc9855350f1d72bcb1f5bf141d0c395b9cb801968bc66076fb00db7b607f8b3653b8aa1d8953005579f5fef55eb5fa5a721197b92f9b9f7cfbfd48403df21567593a997e7aafbb12ee1ece0de249a9dae677298f90b26c278f023c5bb55b5466444c641a2d5d38db76bd8fa3065a3e7ec49e07df296417c004646a71580b972fe78e956e0fb010eff1261184cb1b4df39861480ed9683f48765eee824d07f225b9d65ef61064caddc85836b15c43318aff0c824cd92f3ec55c2406262ec6fcd2457961b6fd239df32981539674e4678d963447365ee7730e46ed2da9fe7d113a2f695e2beedf029bcde02a0000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 10 320 1
    0x01749016e001677016a401659016e0016d1016860170d015960160e01596015e1015d20151e016860155a015870155a015a501596015c3014f1014f10154b014c401488014a60150f01488014f1014790146a014b501488014b5013020143d0135c013a7013a70135c012f3012c6013a70135c012990128a0135c011f40126c011a9012300123f0128a012e4011d6012300125d0124e0115e01221012120121201140010e601131010d701113010b9011130114001104010f5010b90105f01032012030108c0109b0108c010b900f60010050107d00fc900ff600fc900fc900f9c0105f00f8d00f6000f3300ef700f8d00f5100f0600f1500dad00ebb00ed900dcb00e0700eac00e5200e0700dcb00e0700e4300de900e0700d8000d9e00cae00d2600cf900ccc00c5400c9f00c6300ccc00d2600cf900c3600c8100c9000c5400c3600c8100c4500c5400c9f00b9100c3600bfa00beb00c0900b2800bcd00b8200b1900b3700b6400b3700b0a00b1900ace00b2800b3700add00afb00a8300a47009cf00b64009cf0099300a29009ed00a38009750093900a1a009660097500a3800948008ee008ee0095700957008df008a30092a008a3008ee008670091b00858008850080d0083a0074a007fe0081c007d1007a40072c007a40085800795007a400786007d10073b0078600768006ff0064b0071d0074a006c30066900678006c3006870065a005e2006a50067800600005a6006780061e005b50060000600005c4005f1005b5005d300579005f10051f00579005e2005010044d004d4004d4004d4004f2004a7004890046b00498004c500402004110045c0045c003f3004200045c003e4004020037b0038a003a8003c6003c6003030038a003990036c0034e0030300312002d6002f40034e003120029a0029a0029a0029a0028b0027c0029a0027c0025e0024000213002400024000231001f500213001d700222001d7001b9001500019b0016e001b900150001410018c0017d0013200132001140010500105000e700105000e7000e70009c000ba0008d000ab000ab0008d0006f0007e0007e0005100042000330002400024000240002400015000150000600006
    x1 10295 ?_ ?_
  · decide +kernel
  let x2 : ℕ :=
    x1 * 0x4fe490faeca350baa854523f38fb4cadcdbc0b7df537c6dbc7385a270eab90aa1d762ca195ff601367d4dd1bf5cf1fd7f0517b8c1d10caef64aece8391d4a561ec616cdcc874f48f9b79e90fa34222fd798e941a17459abd613e71d53049c97d8dc21a985caf7e30132bad8c2c17464d1d7779ff171aaa9863f83bfdbb8ee105e1b531a263d4ff5a20915805fe81f3a857b90250912bb8d2b436a6ef33e8340b0f5fb44cd4ebaabde1422ffc0d7c2f1b12db318e92a774f4f5996627df8f7b61cb3131d2cd2c49954271f6e04276b35cf4693b7759cfdf0890008507340090561b8f9601eccd6e4b14ef28de7fe947ee319a8277a7d31f58c762d43112da6705e39450b4af226a4629ed000df7a62d03c3193b499b9ea5a8dc084ef18bb092cb3eb38bc8f3dc58eec74eac1a56ebe42b214ddb1a86f4c1b6b03f0cab4dddd39325d7b053cbe71dfa40a56b9386dc8fa16f9b5c196786802506ce01202c6276c0fe0bacfde806f2376fbe2a335d5eeff7af5f70c7a6d538b294a23df4d2b8f9fd346c2f5f40364101f89dbdfd388df65e1374971fd521d9fa55f53aa4378adc4d161eed840f531d657c32d5c1b467765afe8946c4038af7682c689324557c33404cddcf8ebcb8a37a035a4384351777f64c1252844657598ea2bc38b56caa496a09ac0131c9000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 11 320 x1
    0x0335a032c40322e0330f0322e032b50343b033e1032880322e0321f0313e032970314d0313e03210031b6031b602ff4031a7030c60316b03099030e4030f30322e02f9a02fe5030b70317a030c602f8b02e8c02fc702f400300302f9a02f7c02f400300302fd602f4f02f0402fa902f9a02d5102e8c02f9a02e0502f0402ed70303f02e2302f4002e0502dab02d4202e2302d8d02f8b02d0602d6f02df602d6002e4102cf702d6002d4202c6102ce802d6002dab02c6102dba02c2502ce802d2402cac02c9d02c7f02acc02c0702c0702be902a5402b0802b0802c0702b7102b8002b08029dc02a3602aea02af902b26029cd02a2702a4502abd02a7202a54028ec02a09029dc029cd029dc02a9f029a0029280290a02a9f029fa02964028830280b02829028650289202928029dc0280b0280b0280b027a2027cf02766028ec027c00281a0274802784027930261c02757026df0270c026df025b30263a026580263a027a20253b026b2024c302676025fe026c10254a0260d02568025950251d025ef025770260d0254a0256802379024c30231f02496024e10250e02478023f1023f1023e2024000250e024d2024b4023e2022e3023e202478023c402289022c502289023880238802310021e4022a702289022f20226b021d5022890218a021d5022e3022200224d0214e021210214e0209a02199020f402112021b70215d01fe6020d6020a9020e5020f40207c021b70204f0204f01ee70202201fd702022021120200401f8c01e6001f7d01f7d01f9b01f4101fb901f4101f0501e6f01e9c01ee701e9c01d7f01dca01e2401e6001e7e01c7101ed801df701d3401e8d01c7101d6101d5201d5201dac01d8e01c4401d8e01c6201d7f01cf801c6201bdb01d1601c6201c5301bf901ccb01c3501b2701c4401b4501bea01b3601adc01afa01bbd01aeb01a8201afa01a2801a8201b7201aeb01b1801afa01acd01a28019fb01a0a01a3701938019ec01a550197401992019b001a1901938018ed018cf018b1018b1018660180c017ee01857018b10182a01884017fd01884018ed0185701749018750186601839017760172b017c101758016e0017670163b016b3017c1
    x2 9975 ?_ ?_
  · decide +kernel
  let x3 : ℕ :=
    x2 * 0x3e5f849119f475ba09cc2e77dd31599eff99d308c6b471ab45d28bfa53df4deaa3ec24216eba39fd088620b36692bd9bfc4ac0e6aa054736baee98493cd9382be3fcb6d63e63a27cff5a718b46637eabce5545055b5ed5e7eecacf0ef4cd064ca77107bd6cb54d401810eeafc25370d653c7355976e585ef5965e1869e2fd79d622043403c1fa839e3bf9533b14c1374828e7b9eeca5b197be1ac0dfd86a8ec03c7177f5019ce204de2294f09685bdc1230ae6864cbd8c4bbb23a2b0a5c330be09ba80315ffcb80c94e40c4637497ea65053e789d8936a4b8d36536a9527812e967ec04a3ff9990cc46eb2ed9b42f1f7cc6ff8dc7013c50d5c4a2a14c5bc5885b9007e48300f865f2f9d50c54a3c70c104e9f37f93ed5004b394779fffe127820f1ef4508a28bbc1fba7ae139269d8179b5236364faece4996c740a5531a177a703faafabccd3a4504adc9961c13c945f41f0b70613aff525685c4614cb3b64dd8e9631ea7f5714c4774c8aa31c886fe7f1ab93bab278ee09870d505f4a39402306aa447141dfdbc4391d462c45a0a018e65f860a3306b3c54205b90320a4be0dfa8219e950b50ceaf756cad0af8e5ce6b8088e7d8b89a290781d1c0107bbdb9f686f602747a823c80fe23a9e8025249a12cf031f44563124ca9ad8d6bf55128a99db850f83f17477901ced701684b8a410af07ba3221093fc3fc1f15a974bcdf4e0c482024d59425f8ad6d97178500000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 12 320 x2
    0x052800545105235052710530705307052260515405082050730516305154051f90505505181050dc05172050dc050190501904ffb050730514504f0b04ede051360506404eb104e3904db204d2b0511804e9304f6504ce004efc04dee04d2b04d7604f4704f7404f1a04c2c04d8504f0b04cd104ede04d6704cef04d2b04b1e04c8604c1d04b8704cfe04bc304d4904f8304c3b04bd204ce004c0e04ae204c6804ae204b00049a704c1d04a2e04a1f04bc3049e304ba504b7804a7904c5904a7904c0e04a7904a0104ae2049f20487b049980492004a790482104a3d049c5049d40493e049a7049b6049020474f0485d048990495c0496b0474f049a704905047370470a047dc04773046dd047a0049620480904656046560458404647047eb046ce04593046470451b04593045930458404629044df0454804683045cf046a1045570470a04368045390441c0463804494044c1045b1044670442b0445804476043590432c043d10443a0441c0440d043c20443a0420f0430e0426904485043680431d04377043d1042ff043950431d0430e0406b040e3041f10413d041e204287042d20425a04011042a50428703fe4040d4040d40405c041e203f7b04110041a6040d403fa803fb70404d0401103f3f041790405c03fe403e7c0416a03f7b03f2103e0403ff30400203ed603e4f03f5d03fe403f3f03eb803d6e03e0403dd703d1403ed603e0403df503dd703ce703e0403d4103db903d7d03d1403be803d0503c8d03c4203ae903bf703cba03bd903c5103c6003c7e03b3403ce703be803b7f03c0603a8f03be803ada03c0603c4203b7003be803b3403b4303a2603a3503af8039db039ea03bac03a7103981039f9039bd03b5203ada038cd03a8f03b160399f038cd0397203b16038be03945037380390903972037fb03954037bf03873036fc03765038910377403765036fc03756039090370b0387303675038460362a035ee03765036a20360c03558038cd03783035ee034fe035a3035d0034ef035940360c035fd035d0035df03576033ff034e0034b303558034590349503684033780343b03495033a5033960353a034b3033a5031b60326a033e10332d03378
    x3 9655 ?_ ?_
  · decide +kernel
  let x4 : ℕ :=
    x3 * 0x6ba154f05060e3540158af6a59441a4613f93e357d0477a82cb33697c5018ad83651b1a5e731d36d0bf44a03ca07e1b5e90bed869affddba4f0554709cb00258450dd319cd11ef5fefc4064567529e89a7ef6013efde4ad9ae26a877add76183cbd765ea339268f855f91b8eb4232940be6daa26268c61e4e78d91be48c603d9f80b280a0bf3b803297e80897fb3838ea097357acc88088c23bbb8bb2c3b4df273d4e0cd3f07f2b1a28ad03c045a16bdfabc1746cde71d31dd537e5ee8f0fe713a871ea98a1353411e3c8bb135514c775e93092d306bb2ae46fa8309d98f5eb5806cd51c545ae79f27deb5d62ba0652460a0990f0b9d4b2583bea81e10f5dd060da1c8a9583320ca876051eec1ec49ba32f25cf6e8d41c2d507ccf29392ab598b303125b9cfe0a76243f41552d36145c349958d6247ba08f2148748ac68eb604957cab30c04767d9722cf4c1dae84f4219ac93675f5f3b350fa5bd12bdd38edef2d661433b27bdc68b48f450391b881f58ec80627d3c8fa763e526b6cf6fc8d7288aa4214ca227aa0a9ecdd278109eafc4b4ac12d1011e7da367a8242d2aef89339fd34d1b563a6b3188b9128a49818e148e0754a18f5b163ba77365b4ba651cdfe5d334aeb3c6717b6170e8ba87f335a0746ce583e429a742e11bed13c1ba9493a05da384481f7c24624e52635488fb2fd597ede90e907f04b746110750506d82c40ec219eadd8f43871954ff080d6a6db6a3fe20bea91412c2104f8fb7ec62000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 13 320 x3
    0x0708007251070cb07134072ba06f7207035071e807035070260701707206070080717f06f900709e07080070bc073b906f6306ddd070da06e6406eeb06f4506edc070710706206ff906ccf06ecd06e2806ecd06fae06f5406dfb06e3706db006f1806e1906e6406dce06da106c4806a1d06d1a06ced06cde06e6406cb106c4806cfc06d7406d1a06d2906d0b06cb106c1b06c4806b0d06cc006c4806afe06b8506c7506a1d06c5706ad106c2a06a3b06aa406a9506afe06ad106b1c06ae0069f006b490694b06b7606bdf06b1c0695a068c406a2c068c4068b5068790693c068010691e068b50694b068100672f06879067c50693c066c60677a06aa4066990676b066c60686a0685b066a8065d60676b067a706621067200690006699066f3066b7067110654f067d4066b7065040663f0656d0672f066c60666c065e5065220643206405067020637e06405062d90639c0622506342064aa0657c062f7065d606270063ba0639c062e80648c0635106333063150645006342064c80618f0638d0648c06351063330617106126061cb060bd062f706126060ae061ad061da061440649b062160628e06054060bd06126060ea060270619e060bd06234060ea05feb05f820600905ece05fbe05f7305f2805dc00604505ea105eb00605405e0b05e3805fcd05f4605e1a05e6505ded05ea105db105cb205d0c05bb305d6605e6505d4805c9405cb205e3805d7505bb305bef05bef05d7505c4905d5705b7705d3905c7605b6805bb305d84059b505c1c05bfe05b8605bef05bef05ac305b3b05b9505b3b05b9505b2c05b4a059f105a3c0589805be005aff058d405a0f058f20591f059f105997058c50583e058a70594c0582f058c50584d059e20593d056f40584d056a90595b059f1058f205811057c60575d0567c0555f057f3058020566d05721056e50557d058b6055e60559b0568b056a90574e05550055f50573f055c80554105460059010544205424054d8053d9055d7055c80549c0558c055320557d054c90538e053e8054e7053d905406053bb05352053f7053700540605334052f80545105307053ac0546f052800550505271052e90524405271051f9052ad
    x4 9335 ?_ ?_
  · decide +kernel
  let x5 : ℕ :=
    x4 * 0x5e8099a6b8c6aa83fd1fe3759baf8862d07e8abc59c9c8ded02a9ae4faa5d23923f1060c6497e8784e1e31fd640da51c29cb3515970e4678b98f68326666c10d401ebde9a7e68086eab677982d2352971138a0ac3baa1fcef8a4e502c94c09f5ebae72b228b29f90924719b93d59bfa740f759d76fb6f465a88e464f535aa9df9613ba376c646c70ac8815ebc723b3345ee4456be92014d2badbe9383f3cdd328ecd9fbd8687b25a748ae7e31d0c7a80f227c98b1b84a8c33ced498f590705facff4c9c97871b3efb24d032b02a197806a01f55fa482404a4265e0aeac317e12f3cb6e102cdc63e1a7d07182bb1345cf00ad0fb24a3d27c1e036f597fe2e4924093795989cfa8aa025e7ef796085b175b2ca52eb657cbc63f8f11acc80e557864cedb540c6fbab86cf2689619b5f4e9da7ce06af26cd3d53aedc50053702c582c99825f01ab9e2ff805d93194379be91e3a13f72917912374c3d370795ae7f942dacc4be72730e0f22e3854f0790447e7e9e63c135b0aba900d0dfd609d37a7ba0987cee7f3c45d55301d44c5297d01e115a7e15dd0ae361a18f07ae313335f23b702ed374bb5a2bcaafd1eab7e8d015a4b02468da60566a7c28d7436d8dc005b076c0d4feef499c2039c7d934e33d439659670f207b156a4a4327a7a96f106e4d33021d87d99d8de0ef4e14b78b886a2f2059e3e4d259cacbf0d63bbeb1322fefb4ee244b4d3d92dba2c185664f128bbe0ba6f6ec6aa573e44d29e6dfc7abc76f77ad745362b0cb052ac8764c98ed200000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 13 320 x4
    0x092130925e0916e0917d09420092f408ee90915f092310930309399091f509033092a9093d509060091e60908d08f9d091230928b08f4308f07090510909c09024090c90902409213090600912308ef808caf0915008f16090ab08e1708dea08e6208fac0905108f9d0900608d1808d180901508d0908ca008b5608f4308f3408b6508cbe08ccd08d3608ccd08cbe08caf087d208d2708cdc08ebc08ca008bb008d3608b5608caf0895808b2908b9208bbf0890d08ceb08c6408cdc08ab1089d00877808a93088fe08aa2088b308b4708b0b088d108994088860884a0884a08b65089ee0874b0893a087a508a1b089850890d0889508a390870f0883b086f1088ef08a39087e1085a7089850874b085f208787086f1087690863d085e30874b08589086f1085d40873c0856b0866a08589085e3086c40853e084c60861f0837c08688085c5083a908601083a9084300848a0856b083d6082d70853e0863d08313084210852008502082b90839a084210838b082320823208223083e5081e70829b082f50835e082b90836d084a8081600845d080ca08214082320807f08340082e608115083130808e07fcb0819c080700808e0819c081ba080d907ff80817e07fbc07fad07fda07ff807fe907f2607f8007eea07ddc07fcb07f530800707dfa07dfa07f6207ebd07deb0801607d2807dbe07bfc07d1907c9207f5307fe907c7407f6207e9007deb07e2707cdd07eae07c92079e007deb07bde07a2b07c1a07c7407d3707cce079ef07cfb07b8407ab207a2b07cdd07bcf07adf07c650782d07e9007aa307c920790e079c207a2b07adf07ba2079c2078b407800079c20796807a5807a0d07797079ef078000773d0781e07a3a077790787807968079860774c0793b0772e0785a0792c07788077010770107797076f20779707779076e307788078a5076e3074d60755d07779077a6074a9075f3075e40757b0755d0758a0745e0772e075300772e074a90764d074f4076110747c073320749a073d70753f0735f0748b0758a0756c07314075f307530072c9074f407323074400744007125072f60738c071e8071ac0738c0749a072ba0735f07233071f7072150726007062
    x5 9015 ?_ ?_
  · decide +kernel
  let x6 : ℕ :=
    x5 * 0x10fafe55a5ebece257f309284db034bf72b9354860bfc7153fcf73777da4cbbea45b44820ae98a749d41552e8d70558ebb00ca4340bd42ebc0be8657338ec10136ea8d7bbab062398437697dd91862bb63e25c6605a44df2ca459766e8822ba59f59ce7a0a6f57f64b145afdb3f85fdf2f228d3d0bc9c17ae7872ccbea7e5450377e613c96974f74999c531fe4f4d9397abb977959963239de030070940bb058b3a37f75051878a3fda5d5bc255040cd98f32a1d8e627d71f2a7b078bc4bb170100294ccd15d8724d186e1058e2a3de47dd09f3378b5f595d2ac6ceef6a899638c4e9bbeb6ad556eb67991c1e46e0a8c5c0726b8b572182b0e4f3c2ff752fa18cdb68ff6231376de8d929652bc604d385d6ae97328c89d3218328dca431bd657424bf55cbe687aa435278a75b5ac613f16d75b59e7482a5a520e2236919076ebf55d069319e54e8bf8943d16791fc9234b6a3e86581810d595d8f16883f1cde39670ab69e1f7b2c50e23a03f8bea2959dc5885d00ab08ff62635c2187a6c47074b5e9a1847d13a45bb461bd20d44a91017f3a2c2d395e3b644e167d98d31131df7e3cb2e769cc3a6d0fffc51cb39ae256ef20f5c5c14c18ac32d9775e30f8426f6cfbe8f98491e5b34ea736affd9e8326bbec5ecfce1d4fd68d8c3c8a1a79847a823f42f6d1592b856c05d04b582b70e302c17b49c06d9a45e5cd7d1db1665815338709a781e037f5072278afe062e5de8d6d861913609e520edb8c1e2cbcf7a85df254ac8c2b2c8e7587b0c79ece43cf1e18bb81e6bd820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 13 320 x5
    0x0b4000b5590b6d00b41e0b2020b52c0b44b0b45a0b33d0b3b50b1a80b4d20b4000b09a0af6e0b1030b43c0b2980b1f30b2020aee70b06d0b0220b3880afc80b1300b13f0b0a90b0400b15d0b0f40af500aeab0ae420aeba0ae7e0b0e50b0c70ad070add90af140b09a0af140b0040b0d60af320af8c0b0310b0040ae9c0ae600af9b0afb90af9b0af500adac0ade80ade80aeba0ac800adf70aed80af410aed80acf80abae0accb0b0220ac440ad160ab090ace90ab180ae060aa820ac080af050ab360ac800abcc0abcc0ab720ab810ac620abdb0ac080aafa0aaaf0ac9e0acbc0aabe0a9a10ab9f0ab360aa730ab090a9560ac170a9a10a8cf0ac620aabe0a9dd0a7a30aa640a8b10a8480a9dd0a9650a9830a7850a6d10a6d10a6860a6860a7850a8b10a9290a6860a7ee0a63b0a71c0a7580a6a40a9290a5960a7ee0a8de0a3110a6c20a7670a7580a3200a6c20a6950a45b0a4970a8480a51e0a6c20a4970a45b0a43d0a5a50a4a60a32f0a6770a6d10a42e0a54b0a34d0a35c0a3f20a3110a19a0a33e0a61d0a44c0a33e0a34d0a2c60a19a0a3110a5000a42e0a3110a35c0a3200a1e50a35c0a26c0a1f40a2210a1a90a24e0a23f0a2a80a2300a1c70a08c09f9c0a1130a05009e5209fba0a27b0a1e50a0f50a2210a01409dad09e250a04109f060a09b09f2409f6009ff60a05f09df80a07d09e7009fba09eca09f2409d2609d8f09e7f09f6009c6309c7209e250a05009dad09e1609ba009d2609f2409d0809e6109d8009cf909c3609c9009de909b7309c1809c5409cea099cf09aec09c5409d2609a3809a0b09bdc09b2809bdc0996609bfa09a4709c6309b8209c63097d109aec09a1a09b2809b5509a830998409a5609add0997509c72098c109885099ed097fe099840978609a38099ed09aa1094890981c098a30970e0995709ab00991b097b30974a099cf097c20982b0955b0991b0968709768097b3096e10983a097a40964b094d4096b4097fe0955b0971d0937b09858096d20971d093f309696094890980d0954c095e20944d0943e0951f098ee093e4093b7093c60925e095f1091f5092a9093b70942f094110960f094890941109231093300937b
    x6 8695 ?_ ?_
  · decide +kernel
  let x7 : ℕ :=
    x6 * 0x4ce08b22b24830f7199f28636d081e90e45fcc516bfa0a455c3e20e6c1c1e1f1abbbc1f195d72849ecd91077a14f268dd23beb1d51672927baee881b4cc7952e827d5e129125d0fa11b74697e2b1f3ddfc83b8e9aa4785de4b8a2de517898dae241afc58d5963dc3f9c600b744c4b2bcf525531318910b9ebfb8617232da9c406c70f92ed39d8e511d07eccd88e9ed41293f52c393a5747913c6fa985d6d737cff846bdef8daddda27fdbfc0d4b638cd02f65c95b6d066b13f824ba330f56a24fca0bc7b592cc39d87a5042bb0706dc9bd7fc7c06babbb0332d7f920433efdcd8f619f36d433380385dcfb4d3e2241b35f8253e3589da7294d0d612fdf60c11d2762b272b7585aaa297e8b25846d57774141fc2fbda9deff986a6c49951ea828fea6d0a4bc04b0433375f117a666c27635dbc238064182d8213b9f192c6a1d5b5c815bc78025097ffb9fbbfd4b88e5bbb12045737cf337cf986ff4cd75e9bced9f782c316f40935097877caee4aa12fa569a73866ec09f6ce1414dd9f941fe4ffb45351f28f160ed68784856432c62a038d1ead19db5bca82bd3f5b58ab2c8438b201f3feb91aada4e12211775dd13ed5b6d47b2609d75ad526315359f51faa7adb1c74ebef10299fa5dbc3d2405e35ba81799b03250f701d69306ed4a5f03b2f2708818a834d7af4108df1df2136324ee92a49ddea8f86a367dee2eacfd738ed206824b2031feeb323855ac2397023a3bf8431fb9e7da2b07b46a4aa0852b779082481834202b4402d837faabc98778cd68482d57158c2fbc6265581e9328d3c9642f08c53e96480000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 13 320 x6
    0x0d6bf0d5fc0d5fc0d5390d6b00d6560d2b40d6b00d7550d6a10d4580d2690d2ff0d3fe0d5ed0d3590d2d20d60b0d2c30d40d0d12e0d3590d5fc0d15b0d4760d31d0d4760d3860d1790cf6c0d3fe0d14c0d3a40d3680d2780d2690d06b0d20f0d4940d2690d05c0d5fc0d24b0d0c50d1010d06b0d0f20cf3f0d2000ce7c0d32c0d14c0cf3f0d0b60d11f0cec70d0c50d15b0cf7b0cdd70cfe40ce4f0d0d40d2780ceb80ce4f0cdd70cd9b0d12e0cd410cf4e0cf120cdf50ccd80cae90cb520cc9c0cbf70ce040cdd70cc6f0cdf50cd8c0ce9a0cea90ce8b0ccab0ce4f0ccc90cb070cb160cd5f0cd9b0cdb90ccc90cae90caf80cdc80cc150cc240cc8d0ca170cacb0cb520ccc90cb520c9f90cbca0cb610c7560cbac0cb340caad0ca350c7b00c8af0c8190ca170cabc0c7ec0cb8e0cb9d0c80a0cb340ca710ca350c8820c99f0c7b00c8a00c7ec0c6fc0c6a20c8460c7290c6a20ca9e0c6750c9360c61b0c2b50c5b20c7920c5c10c5580c5fd0c4b30c4e00c6b10c5940c6a20c6660c5df0c8280c4770c7740c2010c52b0c12f0c5580c4b30c7650c32d0c1980c5c10c2f10c53a0c3d20c3ff0c4b30c3780c7a10c21f0c3d20c3000c24c0c1980c33c0c0c60c32d0c23d0c4c20c2880c1890c2100c35a0c25b0c23d0c15c0bf310bf220c2880c07b0c1a70c25b0c0300c1020c2a60c0120c17a0c15c0c2010bdd80be410c03f0bed70bec80c1200c1020c0120bf4f0c05d0c06c0c21f0c0d50c1c50bed70ba450bbda0bdab0bf9a0bf8b0bbcb0be7d0bf040bd9c0c0120bdba0baf90bcca0bb170bd060bd6f0bdab0bd600bce80bbad0beaa0bb620bc8e0ba090bb080bb080bc8e0b8920bc520be140badb0bd7e0bacc0bb170baea0bd600ba810ba090babd0b8650ba090b8ce0badb0b6ee0b7930bbbc0b6a30b8fb0b9550b8470b8ec0b9be0bb350b7840b9550b9af0b6670b9730b9a00b7480b9370b8380b8380b9460b80b0b7660b4c30b8830ba810b80b0b7570b6940b5ef0b72a0b9fa0b7cf0b6670b7840b6c10b5a40b8b00b4b40b3970b80b0b5860b6850b80b0b5680b8560b5b30b6940b43c0b5680b6760b6fd0b3880b5fe0b4b40b3970b45a0b15d0b42d0b400
    x7 8375 ?_ ?_
  · decide +kernel
  let x8 : ℕ :=
    x7 * 0x21d6283df6c8cfd526f31653fb03f62e770d257c99c949326ff343adde0205a2983a4975cfe478672b1118ce4da3b299d06611b4821dc0a85d5d2af5d228d3cb96180bb76fdd118ba2820268c70c10d5f88753e9b2ddd7dae4356d93e28e76f8394133d32667bb360a957b74df229b8fcf228fa1bae5233c5f553e9510ef3abe383b439d2af0e98b3c3679b5606f74ee54e3d5cc86ce3ebf87d4991755838acd2ad2ae1998ced1398a70df346ba07467e3775acfabb9087e97e2c3352eb946a670180cad5c6aa601095ca0d6dc350c13e710e448f613a302535f4d4008b42b772f2d670bd0bfd5ff3e7b9c9357f2cffde527728ef5b4c2200bc10b947b5dfb1f8ce782ad1470556388fdc9630d32e079295c31c839a636344a2c03303edc36467af7b7ef1037fd63467c47cc903c1b3c666edda4283515bce6483c4286810b164f7dc04482bf20359624de2f15df82fa30318d21c61b5ca13fc1903b394476bd7d83b0a1fa2b16c1c8ed1109890851644a4eb02688e6a373a972c9879e8f8c2ce2919d19d8ba26f8aaebeba3875a0e869062c88a4b5f631bd9de0edd5810c04604ce5ec78f05cfc4f7daa3278a974cd6f54eec9ccdbdd42a9db4d0969386c4e885214febb6eee75874108ffda661064631ea27851afeffc5adfd2b69a07e7ed08611b21fd15a6a363fdff7e4c9a149e669bac89ab63db20a5bb08b1357750f435aa8bb2d7b50a43af35c231c8bef9b8153e30c0ebe2d8aab6908f060a2f1de4856117349a6e204f585692218a3c9ba54b2361fcef222087fef06284cc313877763b702db4bc69272cb87c8997ba2937daa5c3fe01e000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 14 320 x7
    0x0fa230f9c90f89d0f4ce0fad70f8340f9420f7530f7260f7e90f97e0f8ca0f78f0f7170f7cb0f8340f8d90f78f0f7530f7da0f6810f8bb0f8160f5460f50a0f79e0f7800f79e0f50a0f4bf0f5a00f3c00f2ee0f5730f2940f4470f0b40f5550f4560f6cc0f4b00f6360f40b0f3cf0f1950f0e10f23a0f4dd0f3750f2ee0f1fe0f40b0f4650f2c10f4ec0f0e10f2490f5730f2760f50a0f3cf0f1950f2580f10e0f2760f0690f1860f1ef0f2490eff10f1860f0b40efd30f30c0edd50f0870f3c00f13b0eeb60ebf50f14a0f1950ec5e0f1950efc40f04b0ef100eed40f1770f10e0ee4d0ef1f0f11d0ef100ef5b0eec50f0f00ed300ee7a0efa60eb5f0ed300eb320ed4e0f0870ec4f0eda80ecf40ec7c0ee110eec50ea150ed4e0ecd60e9f70e9bb0ed210e9700ebd70eb500ed8a0ec8b0eb050eb7d0ec4f0e9340ebb90e9bb0e9bb0ec6d0ebd70ea510e9ca0e9ac0ec040eb8c0e7cc0e7ea0ec310eaab0eac90ea150e99d0ec8b0ea150e8440ed030e8710e9f70e8f80e7090e8710e8170ebb90e4a20e7db0e8170e5470e4a20e9bb0e7180e5920e42a0e6dc0e7090e4de0e6a00e4cf0e7810e6640e6a00e9bb0e7630e4a20e5ce0e40c0e6cd0e7090e6dc0e60a0e5ce0e4750e50b0e5290e4cf0e5bf0e3d00e6460e5b00e20e0e0b50e20e0e6550e5560e7450e3940e3d00e6910e04c0e40c0e4750e1ff0e33a0e1690e30d0e10f0e20e0e05b0e1690e0f10e02e0e3580e06a0e4a20df4d0e0d30e3850e20e0e5650df200e0970e1690e1ff0e0d30e0790e14b0e1780dfc50e12d0de030e0100df6b0dfa70e0a60df020df890dc5f0df6b0df020de7b0dcc80e1960df020dc500dd130dd4f0df2f0e0970dbab0ddd60db7e0dfd40da8e0de3f0dd400df110dd9a0db330db150de8a0dcf50de8a0ddb80dc7d0ddb80dad90db6f0de120db7e0d9da0db510dc230da9d0d8810dcf50db420d9da0d6fb0d9da0da610d9800d9ad0d5c00d8450daca0db150db8d0d8900d8db0d9f80d8630d6a10db240d9350d8540d9bc0d4fd0d7910da070d7280d6a10d7a00daac0d8450d7dc0d6ce0d7820d5cf0d8450d52a0d9bc0d8180d8270d8180d7550d6830d6bf0d50c0d5b10d809
    x8 8055 ?_ ?_
  · decide +kernel
  let x9 : ℕ :=
    x8 * 0x5e98725485d54789f702098837b181dc27f6fd8245dcee9681b22e0ef02c40a7dc2190477cd22effe702abd6931cf609cab00358b1331769381fe19ef258d8761b6c34ac5fefa436c363c82a811e4a0e445d9b6e49c25b9a0c4a41fdcf132518ffe1c788f519f7c161b7634dd1689c8dc2a8a968f2bbe966d1cfa6c23c5072c08f09efe77f6492a6a066259c048c4999f09d8c99ca56ee5873fdc267a1cbbdd0378f2d866de7f11baa1e07e5ffb2e405ad5b8939f29fe9793ffde6dc922527b8dff7b5bf03b036b3b25ab878f35fe5bcfdeb0b1988897ceffad193bb4f836e092527562d92e30e12b60ef40f8397452b507810425c6dfdae21caa1291641e4391019077c5e0f6a13bb5635b880f2ad042156077ae5b314da803a3f9a9b5071e16584fee9d98a4403eef1c630aa0db46f040b11220c4ca9957d530839a003e4c334003b79dd10ad263bcc265065fcfe878d23cc9e74c67b3e3dd5d4758e7bb9a5dc06e4ce5c0d935c254d961398e0b6be4591f2571a2cc957d7155dbe376776a09f36c754b5c6a8a964b66200a6d6e3cfca1fe4cdbcfeb3e67d3c201948b570905acef77853dd743df51c0eaffc6911276cfb672524929f83d2963d3eb2aad484b36dedcc4f99485850cd60c0437444d2bb6662e83d8913fd0f1d029310e5ad82ef8badf62effcf1f88538755711a7e8df51d34945620e7fd8d0f0a0491403804d49d2c3ea1aea810b694d6bdc83d4452fd80f914e7cd181ab4cdb1a81056650ac3a93f06339f110a73a301641fb62ea3a1b1c401dba50cedf1625fdf57ec74b116acf23ef3f0fc39f739493bed18d7202044445ce67fa7f64c91ae8230000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 14 320 x8
    0x11fc111b6b11f3a11c97119d611b7a11cf111db411ce211b6b11a6c11b9811b2011b0211b021194f11bc511a7b11b2f11c1f11a7b11cc41174211b2f11b7a11b0211a30117e71188c1194011b6b1197c1179c1195e116d911b3e11a7b119a911a7b116d91188c119f4119b811a211168e11b2f1183211553114ea11643114cc116f711841117e7114cc115261159e1176011427115351149f112ce116071138211742116bb11805115e9112dd117511169d1121a115081126511382115ad11427116d911346113dc1149011805115261132811166113be1146311292112291110c114901109411148112561119310fe010f3b111cf1101c110d01155311148110fd110b210ec310e0f112dd1106710ea511346111fc10f0e1113910e1e11265110fd10eff10f1d10d9710b5d1115710fef10c8910e8710d1f10fc210fc210e0010e3c10f6810e5a10ca710eb410bf310b0310eb410de210f9510c7a1104910e9610c0210c1110eff10e78108c910d9710ba810e2d10b6c10b9910ad610c5c10b1210bd510d1f10d2e10cb610bd510a9a10b5d10a4010a7c10aa91086010a131088d10a4f106ad10af4109e61078e106e91096e10b5d107d910833109e6109f51097d10bd51066210833108421088d107d910671107431072510a4f104281097d105ea102de106ad105ea10428101b2108421059f1036510275107e8106ad10a4f104af1084210554106ad10905103381064410482106ad104eb103ce104a0102de105bd104cd102cf107bb10392102481042810275102cf107070fed3104dc102fc104911008610464102570fef10fe5b101fd100770fed31002c102750ff2d0fdf2101850ff0f100fe0ffc31004a1003b0ffb40ffa50ff1e101a3101760fef10fff00fe2e100d10ffa50fc5d101fd0fe1f101940fb400fe880ff0f0fd7a1013a0ff4b0fa8c0fd110fa8c0fbc70fe4c0fde3101850fcd50fc990fe010fec40fdd40fc6c0f9240fc120fab90fef10fdd41001d0ff3c0feb50fb8b0fd110fad70f8f70f9c90fbf40f7800fc7b0fc030fc5d0fb400fcc60fa050f8d90fc120f9510f97e0f8700fb400fb6d0f8ca0fa320f9240f5730f78f0faaa0f96f0f99c0fa8c
    x9 7735 ?_ ?_
  · decide +kernel
  let x10 : ℕ :=
    x9 * 0x1925fd4b513d47d1682fe4752ebfe993b11077c688ffc4ade9cd19273a96311da4f1b60e4fb125549884fa75dbd6c4bba84a511acb308b30a723d78be33b16aeb410620f95195abf6983118fb0f03103c380398ad3c3c528b5b4019f1e03d03a0132144319b3839686d59a8928a497bd07f56f3a65fe1f953291bc3b8cf69d765321e6c15b50d4b0a0e35108ec8d860323b63cfa8ff8caa336a5d89cd178287bd4fb86cdba300a4b56046e2dce6a4c497d86a529ba256bd99c38ffb0956e2db3918e58a3dbe9b3b1bed61e5aa9bdee740aed80b22c1cc6d45c6712a2cbe513b0193dc98728fcf40ac89ebf40938ccf945883e3635be709a95f8fe80cdbd0efdec8e70861db40c023c7e55aa29ac56eb65d2b44115f44a9358ebb7444aef115f334bc7efcc7c1f925e5c7ab1088c21c9798f6f9ba89f49e41c215e8a7dcda3b7853ff69ddd1b6386cb8d781f9d398c9f84e6408cb35f8264a227d4cdf7e56652ddfb880b7b41f5ff972c86c41e1cac6e6b38f60294e0f3c5fe1f25b24eec34af60c4e24b71e3b0f7f70a5bfbf98797b4e0d108b4c80f2e51c19871f6257fa11c5ac2a14017ebadffdea8b261e2cd8d3a59ceddc2c6ee02d615d4e036fe7316f1505ae2b87915625823f2db435a0ec38e644539f64553ac041b9b3214f2a174241605fa794d0f1ef5d8f243ec0a3c9bb52d47df9fd93049857c8ccdda2317d563fdd8b4ff706e61fee21b327bc208192f14a18c68d8ac1b7365e1e318b80ceb5ac264da108ff738079cd2cf1cd8159867e943dee49590843198e07b5205bb0d19344eb9e699e2ebbe9f873066ce71aa9bb34f9a2e614abc9f5b9090308e707671f7bfe16cdf540000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 14 320 x9
    0x1427113f92140821402813ffb1400a13c2c141ea14046140fa13c0e13da313d3a13f8313f4713eed13fb013ea213ea2140be13da313b9613e4813b0013ad313f741391113a7913eed13f3813eed13cd113eb113ba513b4b13e2a13d0d13cfe13a5b1371313dfd13b5a1394d13e3913d6713a1013dfd1397a13c8613b1e13a4c138b71395c1379a1394d13da313b0013b5a13b2d13a2e13e1b138e413a2e1387b13a6a13ab51362313803136b913713135e7136aa137311386c139a71367d1366e134e8138f31358d137e51377c1356f13650133171373113704136aa1369b1384e134e8133e91368c13434136aa133621355113803134f71329f13533138e41365f1379a130b01347013989132f9135ab1347013353131cd136aa13353132901355113317134bb130fb1365f13605131641324512e7612ed013371134431349d132901322712f6612e3a132bd135601309212e761303812f8413164132db1332612e9412c9613119130381316412f571337112e4912f8412bf113029129c612e9412bb512c6912ffc12f3912f0c130b01328112cb412eee12c4b12e4912cd212db312dfe12bd312d86129b712a6b12d3b1323612ab612d1d12d1d12d4a12ea312def12cf012cff12a2f12be212a9812b9712dc212de012b2e12a2f12b7912b2e12c6912c001280412bd3128b8129d512aa712813129301275f12a89129b71296c1297b1290312840128d61286d127e61288b1280412b3d1294e12b5b1277d1272312840128c7127b91279b12561127411258e12a2f1296c1277d122dc1266f126c912507127d7124e9127e61254312165125ac126c912246127aa127e61249e127501249e1220a125d9123361237212417121ec1275f12516125f7122fa12543126f6124621228212417122eb120fc12291124e912471120cf123db12057122cd11f8512363120661248f123bd122eb1247111e8611e3b1256111e1d122be12219121dd11f94121fb120a211fc111d2d1213811dc3121381209311e9511f4911f1c11d8711e2c11f3a1205711d6911f7611d4b11c1011c9711f0d11ea411d3c11bc5120fc11d9611eb311f5811ae411fd01203911d8711d9611d3c11d0f11cf1
    x10 7415 ?_ ?_
  · decide +kernel
  let x11 : ℕ :=
    x10 * 0x14d14f692706c20259ad4009d28a84ef4e91f540f7cd5750ae2e657053d2ccedc6688f36007544aa343193aecf3628e1a2a840c19b1bafeeaaf80e22ba5f6f1a418f6532cdd4bb406eb50001a6d53957e56dde0855f3e8b85f2a350d1f3802edf543333d0bdf0499fc6d580e6c2461acf4bb283bb8c9084bc8258649484e6f79f5fb6c0c9387369b676858c243e95e0e24b3276277001852c2b5aeca1f524ed5cf7b58a20dc6c40e8ad1d3983d543446f0319b5a3665547f20136b72033bb4a1e4280935d8c29db566575699a246217f60c72edad54654d2cc4c6ace1fd01480de944a6d3ce966f4b92cddaaf33ad1f8a395f47d9c0f96a613bb39593d988ab84207eeea23cc3125cf977e8fa9ca9501c1eec653d4711ba6dd7e699965e3ce8b24abc4c19a1301a299140afcf3f79c2b7f5fd5b6796df7232ba09ba92b5b933df17cdea22365fd3a701ee550cc9c2283476d10b2a1269959bbb78c3ba328387d6bd22b1fce9243ee0d8ce21ce60342bdb6fa7a70260aa63237fc0da5441b2839c50c867c2e8d5be165934ec61dc95ac53a60b0e70f9f46286df24b9ceb0144a30c0b4f6c2224921a0580bd24195efa5b1dbeff194303f65cddd0e5f6c7b30073997745d439d4dc1c6e503432943277bb42ca7266e9236ca20b766ea5d66eff59837a8c06342e3e7a43f3c0476e2825fe017c8e857edf0d8c24732b23be4aa7abf31183e717830911b6276a92f4351d6a974a93b56281fb1fe962ef9676c24555a2502d729790d707d1c61186d1c6b3dc990d4c793a61ec6dcf824c4016fcb95de3681404b23ab38bb0e3db853f1d9653c9a3c585eeb5808802a569b2ff2af0bb329c86b6004e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 14 320 x10
    0x1647c1617015e9116431163aa1637d1646d1625116251162ab1636e160bc16314162e716233164041626f1657b16116162ba1627e16323161ca16251162241611615e9115ddd1653015edc15dbf1611615f9f1623315ddd15e911636e160f81604415ebe15e9115f45160cb15bd015e4615d5615cfc15d9215fdb15ced15d1a15ba315f7215eaf15da115d7415d9215d2915cfc15d6515a7715e6415fea15b9415c9315fbd15b5815d1a15d4715e0a15f0915db015c0c159871590015aef15c2a15c1b15ba315b5815cc015cb115b49159e1159c315a68157d415f451593c15a0e1595a15b5815b85156b715bfd15a951577a15a1d157a715b5815ab31565d15798159c315a95154e6157c515e73157a7158b5158b5155a915afe15a861591e156301554f156e41581f156991563f157201576b153601536f153d8156d5156b7156d5154d7157981574d153061554f156211567b151621525215351151da150f915540156e4152bb151cb15180154141548c151cb153d8154f515153152521548c1545015072154c8152f7151f8150cc153d814e47151bc15324150271556d1536f150cc151f8154141557c150451539c1500914eb01504514e1a150451543214cb2151ad1526114cee14f0a14bef151e914f5514cfd14f7314c2b14e7414ece14ca31510814cb21508114c761501814fcd14e7414db11492e14b59150ae14da214c6714dde14c4914a0f14e8314c2b14dc014af014d93149f114a4b14e7414ded14c9414bd114c0d14aff149b514a3c14c2b14aff14da21497914dc014bfe1466d14d571489814a5a1482014bfe148111455f14a3c147031471214a00147991492e148201473f148c5148b6149881483e144ab1494c1497914cd0145501466d1453214820147b71477b148c5144ba1456e14b3b1482f1495b143f7146a9143ac1428f14442146d6148f21439d146221496a1492e1439d144ba14802142621458c1448d143bb1446f145f51446f13f56141ae143d91459b144ba145aa145f5144f614424141ea142531428f1437014172144e7141ea1404613ffb144421441513f3814280141ae1447e13f65141bd1419013e841442413fa11413613fbf14073
    x11 7095 ?_ ?_
  · decide +kernel
  let x12 : ℕ :=
    x11 * 0xa70c44ea3984b3dc388a35bfbdcd2ba5a337f7658132585d772267c6ef64c2487594186d39b03dd2bce176b235b07c6280369c01400a4e80b8d6f1459ac16069f7c602621ed6208058e54eab7700a1af1169533bb8c93997676e55b89d644026ab26eb285272d19b8a65a6435d8b5242bfdb3deec251b845f0b7c79af75a9d3b59dcec7bcff1c9e69b2e8751564652296589343475d041461bf01060af59c5b2c59fda665df6a8b24587ad442300b43e11faead57e9a8cb2a8e83a830b328cb29640ad2eabb44216db9937d3fe8dea675a93a2429ee5805014767fedc5818ec5e1143b1fb1a4c8e6d1c1966524f5f7b7ab102551dc44740f0d706cd039b13a88aa83ee557423ead752f3462690912189da93dd9b00067aa21dd739d58d38af8ba26b97c7e509339c487e89e616124efdae3912f8d39ad81df1f7268bf04599096d8ba309706fbd05dc223f020e0b499dfa2f1356077da0501081e2e5e31d81428b525f5e80f8bcd635a6cc6e880dbfd61db12c3839f082948cabe505a71ad8d1070a5c4e1f9c993f2d22bc38da599263af7b132d83df5b9d4c540075f9f9326235e69af98eff31177c58041f92e04dcb97308b378d100d020d5687ec3d7c0bdda67a6466423b2505f27c8c176e0897f0390d20bae7f40ecd7815342ffc5ed2c14c55db1f7e9eb10c2b8a841e47a8bf96f74e250b54972ff525c43552381dd223d1587f9ba2984cb4f35197fe9a9fc0c5d6a7f81a8cc54c261fe4c1f16a39af1b43aaa891fbd6177224955f0514f6566ac0243d7cc83cb3fdc43bdcf026c62acf198158de2ab205035d78ad720ba1fb1317eb1c4105c6876b4f3bd9d9e7513fa0fb31ba8a5d8fd766028ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 14 320 x11
    0x1884918c27188581871d1865a1882b187c2184e3186c31872c187861884918a92183c6183f3184891857918a561872c1820418510186b418768187e018777186001846b1863c1862d183211818c1874a1880d1807e186e118498186961826d183e41809c18510183a81816e180c917e80180ab187c2184111847a1808d1860f1845c181321853d17e4418498181e6183c61805117eda180ba182c71815f17e8f181f5182131826d1806f1810517ee91841118498182311802417e62180241812317f43183c617ecb17f2517fd918222182311806f17f2517e171806f17a66180d817c7317cbe1837b17cdc17d9017fe817bec17df917e531812317e8f177d217d6317d5417ceb17e8f17e5317fac17eda176a617e4417dbd17c191790d17ba117c8217dbd17b2917b5617c8217ade17a5717b1a17cfa17796178fe1791c17ac017bce177d217a7517b47179ee178fe179ee17c64173d617a39178c2178591792b177ff176d3176e21770017c19179671757a179c1175f2176e2174031788617589178b3172e61765b177b41709d1729b174e417700174d51783b175b617610176971780e1734f17313173e5175111781d1792b174f3170ac1763d1761f1773c177f0174121729b174a81719c173221753e1753e16f5317313172411748a16f44171d8173c71716016fbc174a816ecc1725f16f8f16f171755c16eea1743016ddc17304170f717241171d81725016edb170ac1737c171c91703416da01736d16eea170bb173b816fe9173041701616fbc171061700717106170ac16e2716995170d916cb016d8216dcd1715116dfa16d7316e2716e5416e0916f4416d3716cb016dcd16e7216afd16d7316c47165a81691d16bed16ba2169b31704316da016b8416bed169ef16bc01687816bde169a4169e0168ff16a2b16ad01680016aee16a1c16a3a16ad01692c169c2168e11671f16c7416bed166e316ab21694a1690e16b8416977169951662f166b6169d1167101691d1663e16c1a165d5163e6167e216968168c31657b166c5167a6168a5162e7162331684b1664d1665c167f11648b163c81639b162ab166e316710162e71647c164c7164e51675b1673d162c9163f5
    x12 6775 ?_ ?_
  · decide +kernel
  let x13 : ℕ :=
    x12 * 0x57983d4596741b3fad6e242e5bb5b4a29825e60906490c42c0feaa90dc025a0f10f26c9c03c40a262cadd1ba0def51ddae50d56d7f7046372a3c22d689d269ba2efdb83af3be2353afe6f57503639824a48d1b5f2a820925c1b60b3972c3d0baec1311cd2b6c967ffdce0aa3d27d33244043467f47de572731614ab264f400c9fd67821d5964ddbeca6d1b4a0858e90e76f47c383a13c84647f97bfcb76c901588cfdbd130adc31ced92f7eebeccd6c8032f338499392afa4d021278641406634bf6312b4f3ccd9d103152633777e6d0399bbc093bc64ff74d20457addff86216e1792bd3507c4bdba606c76844f493464fdea7a22f1f6200cd7bd7d2071ae4c7bbb13bfda2fe1216b235516be40b3f0101a40eb526c552ec728c5a2e6fbe841d4dc1eae4c44ec57353ba3f07c404dae3dc87fa9b243b29767650c6868f4d8a709a9252427be38a511b1cbc4975a1151617a7fb5c6bd5b2e698d463eb45cc6e40b2213d8c8665aafc7737a32e4f0ff20cf5beede872411cca42b63dcab9888b1daa766cfd199ab30d21bfa4db25577f11096b60bec7a7a010c7a0079d13d273424d92a2e8768ff1878f36c66d8a2ba6129eac341b011722c76e7c914f1c1761f22d39bd3ab31a6e531f31a7ccbbbd0a758c5f42d4ad69fb8be5a96ffa7b7054af496d72fb9532ca4adc50d3b92a067a7f04972f7b0bddc03a7be7f55989ea48581c2671ecb2ce76670922b02494b740119d7b943469f8d04c55f78c59c377a3838b8fd783cd098684045c0c7d7d9c7b0c0d34863c216f19eabb34ac25cacfdb496e65b84c712215c0f34b65a06c962ba97e47ababf4ff3747a00c67165ab99b20467c296da6c759a9319bb38da5bf4b13ebfbb6ff400000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 14 320 x12
    0x1a8fb1ab171ad421b0031ad151ade71adab1ad331ae7d1af9a1ab081aeaa1a9641a9911aef51ae051ab531acca1a6a31a9641aa9f1ab351acd91a7391ab171ac161a8831ab531a8b01a7931ade71a9641ac251ad6f1a8a11a8471a8dd1a7391a7fc1a7de1aa901a72a1a8dd1ac431a70c1aa181a6851ac071ab081a8471a5681a90a1a7931a2d41a6941a6671a7de1a6d01a6ee1a6df1a8561a6df1a8b01a26b1aa541a9191a6851a6761a4e11a62b1a14e1a7481a71b1a61c1a4c31a7a21aa451a07c1a4d21a5b31a44b1a8291a3971a2111a27a1a5e01a5e01a28919ec91a4e11a3971a53b1a4c31a0b81a68519ef619ff51a5d11a42d19fe61a1991a0a91a44b19d071a2e319e4219df71a19919ee71a1c619eab19f6e19fd719f5f19ef619d5219f8c19d161a22019df71a2e319e9c19d161a0a919e7e19d0719faa19cf819f231a0d619faa19cbc19b0919eab19adc19dca19d9d1a05e19d6119a4619c081989319d7f1997419f501998319bbd19afa19f051990b19cad199fb19de81a0c71989319e1519a5519ccb19c5319a7319e06197b219b90199a119abe197df19cad1976719938197fd19983198ed1974919b3619a551986619929198841993819839198fc19abe195f019a0a19aaf19776199ce19c0819b18191c71988419adc19938194c4199b019785197df198c01961d19884197c119c44197b2195e11971c1941f195d21944c194a61924e19596197c1195b419203192031935c196fe194971919a194a6196d119a28193b6197941917c1923f19587193981945b195871908c1918b192d51922119230194a618f5119299191041940118f06194b5193201909b18d9e192b71919a18d711933e1969518fe71927b1922118eac18fe718cae18fab18e341930218ccc18dcb1905018b2818e3418d4418b4618d5318c3618ef718ee818e43191a918c2718cf918b0a18c7218d8018f3318c3618c2718bcd1895718d8018b3718f6f18c63189c0189fc1917c188b218d6218b371865a189ed18cae18c4518ab0189b118dbc18d7118b3718d6218abf18a92189c018c9f18aa1188581882b18ace1893918d6218a83189ed18b28189ed1865a189c018add18975
    x13 6455 ?_ ?_
  · decide +kernel
  let x14 : ℕ :=
    x13 * 0x4784f6b385c1807e288bd83ccc5972de9db91532c7e381e64b12e83983caee1eb79fce09215d5388781bcf2aedc3629b85d5e96f536d133dd266b495168c6cbc366aba14a2f218a1dfae4c4cff2d7ac623ebb23f4203b53d17b0cecf06a4f716f21a7639b76c26f727433304f2a9158a34dea65c2453a1a5236b92f37ff4a33054933b68aa51c8e193bd4e652b8c6b5e2f37ebdede5f90c732c674142d8770c60baaf84ae2a497f6262e0fc990d3fd96f9d2cb02967d433b9559da4c6f697d129d6de50b024bd1ba9c806b28182a102d7225b2c4929365f78082e65dbc6b57fc1ab7009968ab834290570479083c1f88367025cdf7de879fd81c2a1a6ee371c7fec3bc225ba9443536e2b391feffa98815010c07665217e0c89898b4a82809332210aea9fef6686fd823c7816dc00e25acc392ed7a6ebb0751e6bdab5fa477894c9be10dca18f914301ab9d09b699360a84d165bfca60ec4db958f6eb4ce8c3e4559c91da0d6b0dfca602378b0ffe91a7b116cf3b9a07fe3b9dec973ce9681a8c107294c1b07de567d380e678126a277c6e359b91b8de61c38236eca98b89e73625199e44d4064aa7e416659ea3da7db7a05daa26450c61c7ef1bc9c7772435bd19871c1f7fe9835db2172fd37ec0cb2794951e50db36ed6f1683739bc7ab7b97eb14a321eda702e7035d603ff42a94478723eb2573787b81042214a91941e7e9e9e81ecee16785251fc8dab5ddfc8f9082e4591bf7d05c3ba9eb8142430cd217b198cbf38437a91ccef58c41cbf72ee2f3163597e4b708973f43a9cc233cbef6d79d38171404709bec68f6c17739acea95e0bf2e00525eefe17e8d94b6827ab3c55e230295544ee5a6964c7450a1eb2d6989781ee4afbec680680000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 15 320 x13
    0x1d0e21d3671cde51cd6d1d3581d4391d2771d2681d0d31ce991d3df1d0f11cfb61d1e11d21d1d0791cf111d4b11cc8c1d0881cda91cf5c1d21d1cf891cde51cbe71cda91cd9a1ce8a1d1871d0e21caac1cdc71d1b41cee41d01f1d23b1cfb61c9e91cf111d02e1caf71ce121cc411cd4f1cda91d4de1c8811cdf41cfa71caca1cd4f1cf3e1cce61c5571cbba1cc8c1d03d1cc9b1cd7c1cc411ccaa1c89f1c9711cbf61cf891c9bc1c8f91c7461cb7e1ce031c8ea1ca701c6471cbc91cb241cd131c7551c8f91c8901cbc91ca9d1c9da1ca7f1c5751c60b1c9531c7be1c8f91c8901c9351cc501c8271c8631c6741c7eb1caac1c5481c6ec1c9171c4df1c6ec1c5fc1c4df1c23c1c4d01c6381c4581c20f1c8ea1c7a01c5661c4851c04d1c6ec1ca701c4df1c6381c0d41c14c1c2961c8181c4581c1f11c5751c1c41c41c1c3771c5571c3861bfa81c1881c2b41c13d1c3ef1c2871c5b11c33b1c1971bf5d1c6741c2ff1bbf71c0b61c3d11c02f1c2f01bff31c14c1bdc81c1881bec71be8b1bd321bf211c4df1c0d41be221c2f01bd5f1bef41bf301c0021c0111bfd51c11f1c3e01c0201c06b1c0201c1d31c11f1bd321c0d41bd141bbca1c02f1be7c1bd5f1bea91c2ff1bed61bc8d1c2961c04d1bcc91bbbb1b9ae1be7c1b8371bb8e1ba081b9811b9631bb611c04d1ba441bc7e1babc1bbf71bbac1bcba1baad1bb521b9db1bb7f1bb611bcd81b9721b9bd1b7ce1b6c01b9db1bbca1bb341bb7f1b9361b5581b8821bbac1bb8e1b9811b5df1b5d01b6481b7471b5d01b8821b62a1b5851b7921b5fd1b6841b6de1b6c01b9ae1b9091b3e11b6fc1b7ce1b8cd1b62a1b8911b6b11b5b21b8af1b62a1b50d1b5491b50d1b5c11b3001b80a1b6fc1b4b31b9091b3691b8821b2011b7291b8821b4d11b0991b53a1b53a1b6751b3b41b7b01b5671b4681b3ff1b62a1b16b1ae321b0b71b40e1b30f1b0e41b15c1acac1ad151b0991af5e1ae411b0f31ae321b2e21b32d1adab1abe91b3ff1b0031b21f1b4591b24c1af6d1b2011afd61b03f1ade71adab1ad331ad061aeb91af311a9821af8b1b08a1b3691afc71ad6f1b1201b0301b30f1ab531ab621b12f1ac9d1b0031ad9c
    x14 6135 ?_ ?_
  · decide +kernel
  let x15 : ℕ :=
    x14 * 0x6aef53dd71b25e1217f719c66b76f27f96d1fc171fd888f9df04e050da79846383f90692856178fe1a4f69cf9be32ddc1b83a6dec32f990b2bc0c78ac431c81db80a61a80940c9d41210ad9788ebf5993f7a63523bd7c96d9cd5254ab4fc84f330a6f9e1df8ea8d6733b09df311a9c977d60c9374bae0600ef5f8ce942d26e3669ebf8087f4b7cb12612b314617c743dc48dd0d7676772d76f2a909f4ca2541accee7c914e97175ca9d41760d7af8a3b4d08093d31f75ee08ed9a49431b999268ca135bccea9914cc046efebd05e708b05e562d3c671c8894e2b3c88d48f971c94228f272453d67bfb4d62b0cb899f3df276da10ff8913787e008ee62f574328de20fc966b3371258ebc1a350f49a884e8587cc58d4a818cc790efa288616ab801f3b72be9a24ceb7d2d14a03e7f0b14d327840e0aa26323bccb53074cfa7321453c152cafbc9b61a8dc7282f8390613dd2b329e4e2ccc3521ba1062f2143f5e57ddf1291b12cf9fbcce505f39c039b67b7570edfb916e77a4c270749e5c07d323f347de0384772ef901170e37179204d83a6785572887ed13d3685ef454073c3d16a60737d8541e6596a99e17697b68131277fce1949df5fa3ef59f6d0ec69e5db536e6e161f31babb157e44708dd7c5df41ed28aca9da058dc44a015c29c34ea010b6d3dcd7d5a9ff58126dfad75efc7200860d21489b9ba41ba38b61481062da04c5329c9ab421a45a8a0c5729f79c7a715313b95b675d3ec229f178b40d8ada4b744962f793723fac78f1fe5f182b456539b3fd9a844f97b5bd4b3e08c40f81866dee2c8247e5be7f2d781637caa1de941a30116cbdc4d000c0069ea1494fc1f4ec527b393bfecdd4217d953505110b3e8667acf8904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 15 320 x14
    0x1f69e1f7ca1f78e1f86f1f6081f79d1f9051f9b91f5f91f3ec1f3a11f6351f6bc1f40a1f5db1f5901f2841f3561f5181f4af1f7341f3291f6441f4821f7e81f5631f7251f4fa1f1a31f8061f4a01f3831f6531ee971f3b01f2751f59f1f0771f4731f3a11f02c1f04a1f4191f4eb1f2cf1ef001eef11efc31f2a21f11c1f4821efc31f1491f0d11ef1e1f1fd1ef1e1f1b21efa51edf21f40a1ef3c1ef961f4fa1ec4e1f2de1f40a1ef001f1581ed111f0951ef3c1ed891ed2f1eaaa1ee791ee791ed4d1ec991edc51ee011eeb51ecb71f11c1e7f81ec6c1ecf31ec8a1ec301ef0f1ed2f1e87f1f2a21eef11ef5a1e9f61eaf51ecb71efc31eb9a1eb221eab91f01d1e8611ead71ea321ef0f1e9d81e8521ea7d1ea8c1ecd51eff01ea6e1f0771eb041eb5e1eab91eb131ed981e8f71e87f1ed021e4dd1ed891e5fa1ea411e8bb1eac81e6cc1eab91e8611e2761e9d81e5af1e3571e8431e8bb1ec6c1e6ea1e5cd1ea051e4561e5461e4741e4fb1e8701e5fa1e9601e5cd1e4831e7171e3ed1e7171e7ad1e5281e7621e7531e9601e96f1e89d1e4fb1e4291e3391e7e91e7081e6451e31b1ded41dd5d1e2ee1e4381e3c01e3fc1e3b11e1fe1e0f01df791dfe21e1b31e3ed1e3661dcb81e5461de5c1e0871e3cf1e0f01e30c1e3ed1de5c1e4381e2491de4d1ddc61dcb81e22b1de4d1e14a1dfe21e5371de6b1dd8a1e1c21dcf41e0001e31b1e00f1e0a51db9b1e0e11dcc71dd301de5c1dd7b1dd6c1de6b1dd991ddd51d9ac1da241e0001dd991de111df4c1dbaa1de891db411e0001dbaa1db141d8cb1dac91dcf41deb61d9341db141d9e81db7d1dbd71dd211dcf41dcf41db321dc131dca91dbc81d9521d89e1d7cc1db9b1db9b1d8ad1d9e81db501d9341d7361dad81da151d79f1d8621d9431ddd51d9341d30d1d8cb1d22c1d60a1d5831d7f91d4931d6191dbc81d6461d7271d4b11d8171d8801d7181d6dc1d6371d5fb1d5651d98e1d97f1d7271d41b1d8da1d5b01d5ec1d8531d7541d2fe1d5741d30d1d8da1d6551d3671d4de1d6821d4841d4661d03d1d2b31d5fb1d5a11d31c1d23b1d4661d3851d3d01d50b1d2861d4c01cf3e1d2e01d41b1d7901d3ee1d4b1
    x15 5815 ?_ ?_
  · decide +kernel
  let x16 : ℕ :=
    x15 * 0x22e8a8e18f30f6a8f712cf0ffe54d1faaad96d3847a4469b2b340cc23bebabd56d0ba0e0afeb94f4bcb29b6156acabaf53b1cfa5a84fd70ea9b75a3ea41c279274265fd40ec2ac387f75dfaed46a55dd4178913cc16c588a5e070e044292fb5c1f0ebcc63a16aedc70ae768a9eaef5ba9db33bf3b251019c70be7666c35cf15e59771ef094fbaf459d411978c6745bd2cbe79f93c73f9d41e981376b3f3f6aade051cb6e6900adc7d1d96b7cb82fff37cc7d9982ebea22b2cd5cff7ba8e2ddf17097255fd0195782c22b4376f09687c6b464bb2046d1668a9ebfbd0ae6bc5062e274e140b7470ded97e0186dc724806876a15cf6532d12e93967cfca70affd380206ff954deaee5e3a629ef0864438cb9fef2606db370f101a4bb5333f84f1e45a4ac8e6f8bbfda2a5f66689ee613c7983bf7ea382886f32e45a1942dc29c068031e032eba8cbc8fdda1c4585c36c942eaadeee5d614d2374fab22dbabbe52246a257dc42f2ce4f31f7f892871c11b38089f259f23e11318e1ca82b560f63ed68462b39497a399f033ad512ed30f601ef0d17d10c7cd0987a7fda0e8e02e512267919ba596883469432592c8fed6d0c693ca2218ae915aef4c9d53f05488486a2802d03217ec68d332cbb9960689f5163bf2480244fab2d79d19d7c6c47265459ea7dd3eb7089e3c40e00fa4d0fef49eb2791690484810e4bce2123cf019c47e1febff95f1fd4e43e457164a7104faa2426e8ac50025bff6a5a5102816f95a0c7ce4b1d8a0c4a91bfe6d7748c847d785551aa3470af599af8473caf9f41b1064279a0539d1877b8165d7ae6c244db31d1f28b98e9cc4a216fcdc6d1794a1ec11d211b335d4a9a5ab270280392d4cef9c665e9f92af903c5a4461e86e6aebb19cfc96a784d8d0d1600000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 15 320 x15
    0x21dd121eb221e8521ba621c4b21c8721ce12225421c3c219b721edf21d3b21a5c21c5a21d68215ca217e621f2a21f0c21bd321b2e219b721a892185e21ca52211921d1d21b2e21cd22183121c9621c692196c214e921c0f220742179b21c6921633216c92184f21c0f21912217aa21999216f6216602187c219f3213db216ba2184f218a9216422177d2198a21741213092166f217412184f2168d216ba2187c21057214e92175f211652141721741216d8216512194e214bc21606212fa210b12139f2120a2193f215ac20eb320d1e20e86213632157f21435212732120a215432159d20f49210b1213bd20fee213db21264213cc210752131820b1120efe21165215252133620e0e20dff2136320eb320c1f2143520ed12124620d6920d1e20d9620fee20c9720bf220f3a210842100c211b020dc320e7720a0320d6920fd020c0120a2120d5a20a1220d002102a20cb520a0320efe20c2e20bc5209f420e6820b3e210ed20d8720c792076f20ee020a5d20bc520a5d20e1d20e2c2080520c9720c3d20b4d20e0e2117420bd420e0e20634208b92068e2087d20b112094f206ca207f620a992066120b4d204f920cf120850207c92094f2055320b0220562203af2080520c6a206ca2087d2049f2080520904209042035520ab7207332085f20841205e92065220823204db20463208412080520760206e8207d8204542012a206522080520382200c12089b2078d20634202472010c2036420751200ee2011b2066120247206e82020b206431ff0e201de205bc1ff591ffb3204cc2032820337201cf1ff861fd79202292011b201a21fb8a202741ff95200df1fb5d1fd6a1fec3203a02028320166202ec202381fd101ff861fe1e1fdd31fbc6203a01fa4f1fe4b200491fbb71ff1d1f9b92030a20373200b21fe0f200ee1ffef1fab81fa8b1ff861fa5e1fe5a1fd881f9141fd1f1fc201fa5e1fc981fae51fc981fdc41fdc41feff1f8601f7521ff681f7611f8ba1f9c81fba81fab81fd011fa9a1fa131fb301fa6d1fda61fa9a1fc021f9231f9321f8d81fc7a1f6081f5901f9051f9051f98c1f7431f95f1f9f51f4551f7e81f9d71f95f1f77f1f5db1f7071f2931f77f
    x16 5495 ?_ ?_
  · decide +kernel
  let x17 : ℕ :=
    x16 * 0x348112bd5bd0aec6cc3e3e452852d734ff8e1aa717a666d1427a62b1d5446ed282cefd069f1e5126f3768a363e42c07e67304c377ea1a2bccc018c438fd3a057a8991d73dd0cde2c42b27994995ba75b3be9180a68997461202941f84f2139f8a679abd7a35b0552054ec3948b9abadb4c14f4ed0d6be2ccd8bfb7e614d29f645e9e1871a90478c022a6b4ea6d8212b6b25dd9cd13250a1200ca82c25051cfb11818350f78d5d73bc7250e43110a9a1866c71979069fdf9899bf4ce99a3cb5dd261a476ed577f5cff0c25996fe3a93590f6e3571130c251c6de62a7bfbe8a4e696e92fcf1a0809dfaa078058c739359962f9d29f5ed8d0dee8181903f5a73216d71c142ee6d300506da5be8fc021eb2917234767922f65e752fdbeb0491e21d3238ada88edd83bfb5f58b706bb058db94eaa8ff140df1eae4978cc4b5b64a6a4f2eccca64242a57d8dc8af76a4246760e6a2529e6ba0760ffec5a7801bdcbb9d77c823ea8ba554e31301e36d255d11dad5d092399fa864b58d390fd73b93f5165b6f8d1d53b0d8df217014a4ae646192a42212d0c8c88a3fd998feb58da410b8cd5dc4fbe00635ee3650e7fed59221d1ab7e2393d17164b4b05c44a34a8162efacf5084153df3c2f9bdc73a6fc0d3b3471852afc9fc92d1fbdb30aadca5f38a6392a0c1df78e5cff75b2a3bfac5acabffbba8d419bceeb2e0363606b352b2531eea4a1d1178a220ae6d832793a8bb0dd2b55c33a2da0a20b96e631e5a4ea1e0adabe46b23d7ae7ac3af22a87078cb4e44088824c3f69c72ef3fd0e52354f2c9d2fbc123e118470cd76ea79958a34353739004ebf74e44c0bf31d135d56f4960803fd4775675e35499187edc5842268c14d11a173ad8ef9bf22f3cf9eda15ed299b91ae5f74af3000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 15 320 x16
    0x2473e240ea241802438d2465d24333242162463f2442324531240542480123feb245d623c8523e65240ea246f324243240db24054240ea23fcd23e6523dcf23e4723d0c2428e23fcd23f372410823f0a240362439c240452424323f462417123f3723dc023e38243152391023fbe23ded23bc223dde23b8623b0e23c4923ca323aa523e47241622398823b9523b5923b7723da223e7423ea123af023b6823b2c23bfe23d2a23a8723e47239a623e2923c6723d1b23c6723a2d23ab423802238e3236a923b4a23c0d2377b23af0235f5239c423c85239c4239792366d23ad2238a72377b234e723ded234d823730234c9235412392e2356e2386b2378a2395b236c723b68235e6232bc235f5235b92392e235502390123703235e6237c6232442347e236c72383e2366d230dc237d5236222349c2346f2343323703239102364f234062358c23280233f72303723316232bc23082235f52346f2378a2368b238c52339d23073231cc232bc22e2a2346f2303722e8423019233e8231ea232da22fec232f822ea222f83231cc22fbf22d942300a22d58230be22f7422ca422f742308222e0c231cc22d4922e93230a02317222fa1230282320822f56231ea22d3a22f8322fdd22b5a22a1f2309122cc222bd222fce22da322dee22a5b2284e232e92314522e7522ede22ac422d0d22bb42298922fb022b96229a722c6822a2e22cc222f0b22d3a2294d229f222e0c22e2a2298922c0e229c522dc12293e22a4c228122294d22bc322d7622a97228992295c22605228a8229b622821227f4229d422b962266e22b2d2266e224072285d2268c222722268c22c2c227f42287b22902226d7223802228122551224e8224522239e22506225f6221af225f6223802235322515228302281222038222362248e223ad222db22506223e922065226e6220bf21f752247f2229f2292f22218220382234422506222182273122461223ad221af220fb222722247f221be220dd222f922074220382246121be22213721fc0221fa21ffc21fa221be22231721e67222ae2200b2209221e672204721f572225421d9521dd121c9621a5c21dc221cc321dc221c962206521def21a6b21b5b21b01
    x17 5175 ?_ ?_
  · decide +kernel
  let x18 : ℕ :=
    x17 * 0xe963b3bfaef79cd7a88ee45f3c2bb7cf95b3acbbc21e6b91f88b62da56103ef0c2b6679c30c5af04453888f2d35515c3cef1a3064df616fa0ab1024ca545c99342609f41d051f336ed18e5d5867c8ee4a0e3e952bcb36f1a745b3c1f1b603cd9b271610f8c88f7474117b0aca4701c2d16d44942638876a05dd511e53f0d7a5bc50420ff159063aee90123e44278784e44cf74e7c3c0e4ec7a323ca110fdefa1b712d2a111da9fe3c46ec421218414d1d12f396332221f087eb4041dfda1dbf846f88611d29914ace974aa4d61c0e9ed5eaf1a01cb3b3895dd5a17747b37cbe7eac1079c1d352c25763d3d5b0a9f4930090ea1200550e7082aa795cd6f38d7b552a8af172d68a976079f473a9aa0372a2cd2ac7e4493d4d4b0e1ef3586b5787ea6aefa45a22e5e144952831235e962278d30d55f83d4b3102e18cd8c898e672d3ffbaee4634efccb25f09e2c404f2e71887630463da555830531530d8177f3282187549910f2bdcc58879bd7cf8878b958484971a6b9beb7a2155ba98bff25c51e2934074e255cb5c32ff444cd26e7b83b40c9d2bdc197275dcc062719eae5f566c0eeabef983ae7d5b014d22d6e70181d79a77cc73d6740ea1e49ce013bacd25a6e06b760d02400b6f4f6207fe889882676bd57861e737fe21f6ffbe874af5aa3bc9589e1c8c347e3b25f2431c3ae075776ecc5b2221f6424758133eaefbe95085bac57fabad5f36a0f855214ff04194eac95fcceb63ee195457cfb4bbc66ef3bfd40e5f0845835de6926e86438576c64918b991dcc26d2df3584e494ed786c6269a3255d4743bfa383bfb7837528271c1b5e731bf85ee6c819974b4b19a045286a8b93211faa9d40705f0807b128d1559d88bd3bf4a64fb511e8bf422867fb07cf476cf5d385bd25d62b6374000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 15 320 x17
    0x26dcc2654d26c0a26cdc26a48266d326a1b265d426a48268b32664c2666a2675a26e17263e52674b26a0c2666a269a32656b2656b2655c269d026610265c5263e5269762655c2647b26a3926511264c62691c269b22638b260ac2646c2636d265d4262052627d26499264992644e263312626e265e3264e42625f267d226232261f626313264e42646c25f71263f425cfb2616f263b825bc025e182625f264c6260f7263f425daf263f4262412625025fcb2628c25fda25e812625f2609d261f6263e5262f5263b825e2725cec25f1725eea25fcb2608e25c0b25e5425deb25d552607f25c3825f6225fad25c74260612616f26151259e025bcf2607f25ecc25f2625b4825cec25e9025b1b25a3a25da025ebd25c1a25b0c25fad25c292592c25a5825f712593b2615125fe925c6525adf2578825bcf25e0925ef9254c7259ef258f025a1c2556c25daf25b8425a0d25a3a257a625797259a425503256d425b4825daf2595925a942578825ca1258ff257b52539b256b62555d2571f25d8225b1b25779257c4259952556c2558a25689257f125521257972572e2556c25431255d5258b4252ab251bb257a6251342527e2535f25215250e92521525698253f525242253aa24edc25116250082546d2535f25350254f42518e2563e255a8253f52557b2545e251342535024fbd24f5424db0254b8250ad24edc2501725530251f7252ab250712529c250bc24eaf253b9250da250622508025143254a924f0924cb12490024d742517f24c2a24f362531424c2a24f2724ddd250262507124eaf24e0a24c7524e73250e924c0c24c9324e9124f542497824b4924f0924dbf24d29248882490f24b7624aef247a724a9524a0e248f124bb224a5924d1a247a724d1a247d42485b24b3a24ab32501724a862482e2476b2489724aef24b492489724a4a249692472f248f124bee248c42494b245c72489724a9524c2a2493c24987248f124b1c2472f247892494b24cfc249d22445f243ba24ab3244b9244f524405245a9244b9243ab24522240f92435124351247c52495a246a82467b243e72472f2438d23ded247c52427f243ab241e9246a8241da2418f242702429d240db241cb
    x18 4855 ?_ ?_
  · decide +kernel
  let x19 : ℕ :=
    x18 * 0x12f6b2e44e48ca725836deec74a8e1a74626fc6afae9018ca35eec9bfd32e9c67581b431b09ba54bfd8ed12abc99b39ab8e2bece6f2757dc4dc616bcf3dafba5605fa8852b1a4a3d91af576ac8904fbb13c6ce4e7a45a778bbb00e0adc7f3c09ba0cf16d6aadda3d76141ff48c3ed19f4b92a9dad11e4bacddbb7632ed4a1871ffa97ac40e16cd0a9339b49ea8529a567db183ae93460c4de4a7a20c22951547638ee9ed4dd9dee0c5d12d10d5e5c22dfaaee305582b518f539e62a9bd517970158894c16a84c354df455c29292ae777eaf221958c647296fccdabcedd004296fffbfc80bfcb254ff2e1afd861a89a6d15256e2f8e6e59b1c21bb330a021c2ba53d7e8e4b6d272b2f31509706ffee453204c0a37b868c33022c81133c220627c2e42c9f6eb4a892476bde57a0661ba0c73ff8c9f00ebb2074f85e90eebb62e69f2bd5ea1ac63ffb967e585dfe09fd75776801758737b3db2d3314554aeb692925d2b34f86ebb5d9b4ec11224aab1c8a800816d61c53af1c33e38bfd02cedd818b78cac0c535e06e192d0ce4cc8f495f9e7e5d17b8c0e660f0e48fab8249c492ae6571fd9008886cdffbc2ab09ed9072e147d9c69f866fb0b5b9e19c32206ca9b9a77367c984b3380ffa8a3da8a9c36cddec8d664ef634669e7c21d3e0d92cfd20e4e28b94f214d6a7389d2fde85a6a29cf12cd122ff08f4d15537864d5bc8e432e78e413bcb57e9499c1d8a673e31f0abaa0ea988f1769c754844afdf139c9053a690fe7ef2e5ab7ae838ab0ad9b9a96cc5da0e7842c6a288261697ad366d2fb3076f60066058692808e18b5689ee60ed3e33724e2347bd2473eeabff89700c19ff515e04557dcd04af363851e369a5351c6a30e1f4b3f13947dda67c1c2e5783977e59b05400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 15 320 x18
    0x289b029130293d328e6028f50291b728ff528aa028cad28fd728e242915d28c8f28ed82917b28c802903128f142873a28c8f28c9e2903128adc2892928b18288ed2929828bdb28b182903128e3328a9128b722874928c8028a91288de2891a28b0928c26286a428b6328a2828c4428cf828a1928a3728d7f28c9e28b812863b28aaf286e02882a28cf8286c228adc28f32285d228866287fd28a55287d02866828884283982891a289dd28587280e6288fc2871c286b3283f2285d2283f2282212850028bae281b828398286fe2809b2844c281b82862c2824e285002890b282e427f8d288de28b452842e28a0a2824e2824e2834d287c12833e2842e2832f281e5284a6283d42847927cae2814f283d42844c2807d28050285002807d284a62829927fe7281c728131281e527e4327e5227e34281b82844c2816d282b7285a527d712828a27f7e27f51284972802327f8d27ccc27c272806e27d8f27c7227e8e27df82840127fe727d6227eca2808c27c6327d8027e5227a2927baf27d2627a3827f8d2770e27d08279fc27a1a27a83276b427bdc27beb279de2795727baf27e3427c3627aa127a3827c0927a2927d7127c9f2745c2797527cae276a5279a227f06279fc27a2927bcd2781c2793927aa127b912732127957275a62742027a5627489272f42770e27b4627d9e279ed27aec275b527696278ee279ed2760f2750127420274d4278d0277682756a276e12717d276ff277d12754c2742027b462745c26fbb2742f2770e278ee276b4277a4278fd2726d26caf274b62792a2788527240272c72769626f07273b7272042755b2734e273d526e08277b3274b6271e626fd926e712715f272d626f8e271d726fe826c73270c92733f270e726f07270d82708d26cdc26dae26f8e26f432702426fe826e5326e7126d9026a2a2719b272e526f7f26f70269ee26f2526ba126c37271c826dbd26ef826d902723126a48272f426fd926c6426eda26e0826c6426b292712326c28269a32703326cfa26d8126d6326d27268a426d0926caf26aed26bb0269c126ecb26b4726bfb269d0267ff269a326e3526df926bfb26ac0267e126ef826d5426b382684a26ead26a2a26700
    x19 4535 ?_ ?_
  · decide +kernel
  let x20 : ℕ :=
    x19 * 0x7fb0cddcd901dd451f98ddc4c243ae7679917784687c1940cdc79bc7b92f15b603fbc76c02183fcefb630bd993c537fc82ad2fdfb8a643c09f82aa4ff756383fd57993938861e79dcec4d77dd7cc9a9667276902a1ec3a6c94df65af6a7ab4a29ece1b4ee1835f1450ad76936ca356ac6c12530b8d94d748b8107eb575f62b4665ac4fd4173a1ca65040fcdef860a806c514139965fb6dffa07b5a4f2310e56b4500ee8ba98d5cb92de159d33e0692d0f422992adff81edb73b5c95fbccf234b4a1f6eeaf1ae99db3e93d58987b9b7d37acc82a803f83a71c2b1b2c437295c5f1bf1270af5d9bcc2c419faa332ff349a2da581d55bb93102b678a2c62ff79b034009ecbd4e89c2a2c48e74432352e4cfc16f2246bc14b115fb727cb1c986766def64be6279d9f405299ef1cc83499e6366dca0c276d0246a565e0e4452bcfe6e895379e1b668c40f92b3f1fa5df2230e1ec0d6bd1f7647895a8c5b3b3c28079bde6f04c3020b3532f29d53c6c7b5ae4fd10e982790ed10c1b58b7a31af293205773aff2201036c73cf990acd99a970911ced8fbfa746b919f730b4a7e02d9461735ad4f3066976680f9500e7b0d51bbe561fa766a55afb8f203cac6618baf53c6149846aca3d8b28c96142f9c6723f7f4ff7218250724facf707919ad3e2866dbf38c130a8c4b0e7b507e129c3a8a622222bdf149fc1a2df8b9a0ecf46d83ede241d4e937fb823e5cdbb9aaa38442441ba9a5f1f296d524ed8ee18eac849b96be6707261091d300db7900b1343448d0b90d84f69d811321753050af270ebc7f9494e91cf44be0cfdcac2655cfb6a24e74fe1c2b2796278ef1de185a476994ad0c1a0ee899e4b1ebed84db3ccacc04b2bdca7b5b9d35a299569abc63cf5d5e36cab57308cf4e6144d87634040f35e531000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 15 320 x19
    0x2b6292b6742bd6d2b7192b7732b5a22b2d22b1c42b43a2b22d2b60b2b02f2b1972b1d32b3862b5de2b6472b30e2b4492af8a2b2ff2b20f2b4852afa82b33b2b2782b0d42b2692b30e2ae132b6742b0892b5fc2b2002b15b2b02f2b3e02acab2b6382adf52b1d32b1e22b3a42b2d22ae7c2b1a62af122ac8d2af7b2b5b12b04d2b1102af8a2ac512abf72b33b2af5d2ab7f2b24b2afe42ade62ad052a7742ae5e2af212b1102ad142adb92ad502ad142b1012ad142af3f2ad502ae042ace72a9bd2acab2abbb2ad142ab432ae222a9bd2a8912af122a6a22a7dd2a7b02aa442ab072a9632add72a5a32a9542a5a32aa712adc82a7ce2a7ce2ad5f2a5b22a7ec2a9272a6a22a7bf2a6cf2a31e2a9cc2a9ae2aa622a6fc2a6fc2aa442a3692a8642ac332a7ec2a9542a8372a03f2a8372aa442a35a2a8912a17a2a6482a44a2a4952ae7c2a7dd2a5582a60c2a31e2a1982a2f12a5b22a5b22a1892a9cc2a0032a6572a1e32a56729eb92a53a2a8dc29ef52a12f2a3f02a3a52a44a2a4d12a7a12a21f29f7c29e6e2a26a2a0f32a3f02a6fc2a03f2a02129ff429f312a4b32a3f02a7472a30f2a3962a0b729c162a0e42a387298562a34b2a2972a51c2a1022a26a29f9a29c7029cf729ee6299dc2a28829fe529e5029e9b2a21f29e5f2a4682a21029df629c07299cd29d7e29a5429f5e2a39629e3229af92a0f329bad2a21f29d0629c8e29d4229a3629d6f2a12f29ee629e1429be929bf829cac29b4429aae298bf2971b29f2229c16298b029b4429a3629bda29a902980b2967629a9029af929abd299372971b2969429847291a8296d029a5429fb829cbb29b71299eb29a8129aea29a54299cd29892299dc293c4299eb2943c2938829667296a3295772956829aae29adb291e4293f129649292d428f322977528fd729577298922918a2942d29b532936a294d229676293c42927a2916c2952c294a52935b2944b292892932e296df294ff2929828ff52915d2925c292f22908b2925c290d62927a2917b293792952c28e422904f293b528ff528ed8292c528c26293c4293b52943c292202918a2927a28d16291e4290d628b09290c72942d2905e2915d28ff52896528d70
    x20 4215 ?_ ?_
  · decide +kernel
  let x21 : ℕ :=
    x20 * 0x1c43b7280193bf29c368a69f5352838cccd886a64323df78612074cb32b8eee4f479d10bcca454c2112ed0c417501dfb18bf0cf746c7cc21c76ceef4b90a6d69bbacbf9afcd72ef695c7170333aa647ee6364baf274620bfba04b006d2bc3a475da79e1c47b36b1e48eadc700c931f3a93ee9d77e86058b7a0a8d71a6526459b214905418e314c4a8d2a6b87c2d5f134880b335cb599736ed7d9fd3f334f8ffd7c51910ff91918ed2cf720dae788cd9c1e31ad97d03c879cbffc36be0c919f4538b034e7b8360db3c6cff6401d594bdbea7c851227262b060a591301a43b80a776e897b25e7e528215f9f1fd60081053d43660a26c0a6f351808da3c91be11c47025b85e08567973315e89faaf8720477d28ce36e8a7a1b85232c3a3a2cf7d606f858c38bdc382a72daa1a30da70303e04a4ccc6f07a0d29cc75a90e01acf7b894361d13cc0555ca08253a3feb4ac55c05bd30de4e30ec43935c0cbf6c7115a7a9414cad21fe493f74ae5ef2134b63e7eb77955840dc36f9aee88b33845a041e5baf3ea1d3930da90e80c3565ddddc4183ebe15b517d59cc47b6334c360794efac5b8dcb93745028a340c34e9485a44c5dd14633eb9fb3f295de8356f2fed5d351d5d75d735985355a1e73bb06635388516ca1cb354e97463e88c61f178ee9fae0b53a1fb73de27fdd542640239c898d42a44ee3f12f2bd25e687b1ac6c5b4c5dc46ef3d1107dd2a5e83cff211ca569af9db7e80c3fdb105b998f80a75e23ee1e2b6226e79acdb8c48a2a8c81c70840d6acf269570ccd3a9b9dff1f6f55fb1d255b01405f8d382ebccdb6bfba65432921e9ffeabdade3e8acdc3ef34561a031c64f6b366534a2a5f106ed76961a9459d827678ded766118d1e92d273fa42c18fef5c25be4563ffab6c55560f5ac07f4036f000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 15 320 x20
    0x2dd5c2e04a2e12b2d98d2d9152dd3e2da412e1df2da502d9d82d9602db5e2d8e82dd2f2d99c2db5e2db132d7bc2d6722d5fa2d8162d3482d3932d9d82dc302d6632d9152d7442d9e72d7442de102d97e2d7172d78f2d5732d7802da5f2d7ad2d8072d7f82da412da322d9242d9c92d4b02d7bc2d4a12d4292d4922d8612d9ba2d6ea2d9ab2da322d5822d9ba2d4ce2d8162d0002d2c12d7352d0e12d1772d22b2d6ae2d21c2d7802d9512cfa62d4382d5a02d1862d3a22cfe22d41a2d87f2d30c2d4dd2d41a2d3842cbd72d6cc2d0872d8072cec52d5552d0f02cd992d1952d2942d7442d1592ce6b2d2672d1b32cda82d13b2cdd52d0ff2cdb72cf102cf2e2ce2f2cf102d2762d22b2cc5e2cfb52cd122d32a2d0c32cb9b2cf882d01e2cce52d41a2d0962ce022cc042cac92cc4f2d0b42c97f2c9bb2c8e92cf3d2ce022cf012d0d22ca9c2d2b22cf882c9162d1b32d2a32cd302ca242cb322c9612c9bb2cb142c7f92c7f92cf012c7db2ccd62c60a2caf62cc042ca422cd8a2c98e2c50b2c9522c5292ce5c2caba2c4c02d03c2cce52c7cc2c7bd2c8622c89e2c4b12c9d92c89e2ca152c8262c1c32c8442c1872c8cb2c7542c6dc2c8172c8e92c50b2c7632c31c2c89e2c6732ca512c5a12c5472c8082c79f2c6732c30d2c4752c5ce2c7722c9ca2c3b22c5292c8352c2fe2c6282c4572c3672c1e12bda92c1782bfc52c5fb2bf7a2c2862c3672c0b52c6a02beb72bed52c23b2c4932c6dc2bf892bbf62bf982c2592c5a12c4c02c3d02c4752bc8c2c5ec2c4392c0972c2b32c2772c0882bde52bec62bbd82c1e12c11e2bff22be8a2c20e2c11e2bc7d2bd4f2c01f2baac2bc232bb7e2bed52c04c2c4de2c12d2bc5f2bc9b2c2952bf4d2bd8b2bcc82c2592bd6d2ba702b9bc2bd5e2bfe32bd5e2bcd72ba612baf72b98f2ba432ba702b7912bc6e2ba432bf3e2bc502bcd72bf4d2bc142bbc92b9082bd5e2bc5f2b9da2b7be2bc232b7be2b6652b4582b7552ba7f2b22d2bce62b9802b7552bd222baca2baac2ba7f2bb8d2c05b2bbf62b6bf2b5a22b6ec2b9532b6b02b7fa2b70a2ba702b52a2b9532b7dc2b14c2b1a62b9532b8f92b6b02bc232b15b2b4a32b5de2b458
    x21 3895 ?_ ?_
  · decide +kernel
  let x22 : ℕ :=
    x21 * 0x26e24824d5f79487330c27ed876b3c383457732c404f79456f973665d6179b79c89242e9b77f3c2d5f49d0b3649cc6bd1e07853f0549b3208d7912cf436f27456f9e1fa959d28bf2bb90ae4475ab2abb87c6a3635d49fc39aad4500bbb86486e885423da25fe285ecc8c51f4cc8f8a503e6f7dca3554c545ba2cec9ebdf4ba4d50ab103a1e7a613d4e8a733665ccb6af4b3136e0aebd2d4e6fbb42aa4bd82896d5c0cb9d655c15d1f56be3858b085ddf1a0423ae2b38a7eeda24a3f9ae0677f7ab517fb91b2fc940fbd4eb30c707262a0c0b289d92a13a3d84b1181ef1e52edaebf9fd9be134b3eb18da7e61b67482f29d44fe445f607afb72a2a3c950f1b678324db91652011fa60fd18cb5b3ce5e799775575eb0506c74c442d4c7706292976af0c5ae18e913d636b4bb1fcca00444965ba7c210c1b2ebbe80101a5d29c032d179624a385488673ce7bed8076057f2ddf2abbd0f60688298fd4ccba3a329aef9e364cd7c830099ecb626ac83d49e79749b4826925f0e501c289a152339bb7af67462d4668b30e9adc5c0194546d7f89ca76fc57e3d75907a70743ebf3ef2b1fd8d805190939e7e099ed7b6351a2527600577d40619db8b8715885d664eaf342e34c837f645e47270e707ded6a4a0220445e3ecb98f6efbbcfbad936dc8c51ef074af6790c07d6edde4a58c0a2dd62cefd44f92b11f1931bac0deba2e576b32d14e7238998e484fa365790bf1e7e53180251ae883e09d939cddd33e2843e2aec91c0f2ad804a1b7e1729423c466d08628ef2579635b0f7ec375d88732941e82bac50ba9cb5a10a15cca6e708bd98a2e6924b29a863b1851753bb0013f4aaaf45ecebfe097b6e2ec3a956fcc64d24b19299f9e733ddb183919785b4538760a606d3fcc2ac7c489ed914b55e3084baed0e9112eb30a70000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 15 320 x21
    0x302be30138300933074130228304f83058e3005730219308132fcf130318300a22ff6730147306063003930138300a22fbe3300752fdf02fd96304172ffc1302192fa6c303092ffa32fefe2f95e2fc2e2fcb5302dc3006630066300662fdd2301bf2faf33020a2fdff2ffee2fcb52fcc42f7ab2fffd302462ff762f85f2f5532f9222fa302fc1f2fd002fab72ff4930138300392fc4c2fc3d2fd692f89b2fc3d303902f5ad2fdd22fce22fa212f7ab2f8052fc012f8502faa82faa8303272fb982fbf22f87d2fb022fad52f5bc2fb022f6d92f97c2fa122fdf02fba72fd5a2ee782f8322f76f2f99a2f97c2f9c72fc972fb3e2fba72f5352f9b82f6342f0852f0852f4272f99a2f5172f4722f4092f9312f8412f5802f9b82f6ac2f3af2f4ea2f85f2f2742f59e2f2dd2f6ac2f3732f3dc2f7242f4722f5e92f2b02f3cd2f2a12ef4a2f5802f3fa2f5622f1482f5f82f0d02f4452f6bb2ef592f6342f4722f2562f4092f2292f0df2f69d2f0fd2f0fd2eef02f87d2f0c12f2fb2f3552f2472f0762efa42eef02f3462f2652ef3b2edf12f01c2ee782f1c02e8602f1cf2f1932f1932f1482ecd42ee2d2ebb72ee782ef682e9232ebb72e87e2ed1f2ec5c2e8ba2ee872ecd42eaf42ea9a2eb3f2efef2ed1f2ef4a2e9502ee4b2ed6a2ec7a2ec7a2ee782e8152ed2e2ef772ed012ebb72e6da2e6172eb8a2ecb62ebd52e5f92e8512ebe42ee2d2eb6c2e9322ea4f2e2932ed5b2e5f92ed2e2e6712eac72e4dc2ec112e97d2eba82eb992e5542e6442eb7b2e6bc2e8f62e4372e88d2e77f2e6622e59f2e86f2e6262ec112e9412e3292e4282eb212e3292e6ad2dff02e3ec2e5ae2e3562e1762e3ce2e6352e4a02e2932e4462e0592e7432e4642dd982e4822de4c2e0b32e0862e3742e9f52e4192e4192e1c12e7072ea042ddd42e2de2e4a02e4732e4fa2df5a2e5812e5272e4732e1d02e30b2e01d2e0fe2e59f2e2932e1d02e00e2def12e0a42dc212e2842e2662e04a2e5092e11c2e0b32e2842de882e0772da322dad72dc6c2d89d2dfc32dda72dca82dfb42dd202e00e2e0fe2e1a32df872d99c2e0d12dd3e2ddf22dc3f2dd2f2daaa2dc3f2dd112dd2f2da8c2d9332e0b3
    x22 3575 ?_ ?_
  · decide +kernel
  let x23 : ℕ :=
    x22 * 0x17f9d56d09aa045601fd1d4e55bf438a8445b65bad325d035a889a7e4daf1bbd2ccb64e0fe7b47a3abc51f4930aaa0242818e35afc69071785c2b410987bc52d8012b057220c39cfbfe2a513e5f3f31fa0bc2afcf7f1d843175d41f979761373c7da16dd665bb1c83722a1017346492a320501ccabc08156b624fac9802291fe7c4c2bee30dda485da61cbc4ed962a1c0e92c656992a04aef816e07a7d2541f2ee34f3cb718510e1be611174458f8abe0bdf32efcb494838cba3e325d556886417fa56c776a04e3f27f80c179efb6c22e19a26cca595cff8d0ed0d1ae88f70ee65e26e469b3b11665abff5b09200276c6a06f4be20582b3529873af24832ae06b0486d7e27dcaf422e5c92ae35bd5a06e3bab4f08783be51593a3661d73d8b9b0d1b36e71d6349c95599540d1bd7954c44861ef798be0412659874a76e92650beb33f92a7dcc7b333af47923f4c1f2d2de502b896a11449b1bbd2187ac7ce0e6d1c6d6fab86178efe9eaa92d2d8b27bed89a8208017064efaca46c0079dc73868609a33bf88ae456ec77a337ddb89bf85f0fa73dac1a5eb9cfa6e16bc775843eba8dd320c16c04cc5d0b8685b91c7d2f3ef0e017cda3401a1439a04b34469f894d86ccc235189e0edb49405c5b79c9fe94345667e25c3903899dbde38189454092e288f90de33502c2b8ebd5bc7e7de2fe8818d4225aeac4dcd34843fc00eee8d0af1da1df862b752e3f115a5b28bbdf08ce3405f05ab1deca33422525e13db60ebb6c9af448bc15395e52f776e1435444c3c0f6a3bf8f8ac0f2d4d6943871b42f29f0f588d06bf89ad06e8b980ab13bb1880ca9d6acc06550f5231eccb3c6c4eb6b578c5af10c09bf9ab01e6560e940bac35dbd46ebd1a362e2d2d804d0ade926e9a0f61ff6e34a90cf201fcce60752d02c28e5b2714ec4c352b632ec8000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 15 320 x22
    0x3293d32b1d32da2328f232a69328b632b5932c9432d1b3295b32a2d325323229e326f43295b328d432a1e325323248d32a96329a6328c532a3c3282f3248d3295b3243332889322443295b327b732ab4326e53278a3264f328c53276c3268b31f923267c324d8322623257d3251432b0e32262326b8321bd321813227132613323e83235231c9532154323ac3216331ffb31f83321bd3258c324603216331f653299731c2c32271320a031fec320463231632055320283248d325f531c9531cd131ca4321273210931fbf31e7531ffb31f1a31ecf3229e31ec031a6a3238e321bd319893207331ddf31c6831d3a31b2d32424321ea321ea319d431d7631fec31d583205531f38318e43203731ae23217231d9431c7731ffb31ca431db232235319c5319e3319b63194d319b631b6931e2a318d531a1f3178b318e431a3d318e431ba53188a3152431d1c31ae2315ba31e933165f31506319e331344320643157e315e73161431b1e3166e3181231650317c731cc23152431d85318a831899313cb313bc318a831a2e31920317e53159c31623317a9319f231803319d43192031614318f33187b315e731443317043195c3101a317223150631911311fa3129f3128131407313cb31533314e83125430eb2316413197a3141631506315e7315d8316233108330eb230f5730e85313ad31470312bd311fa30d2c3178b313e9310dd30f1b315ba309993147f30c0f31263312543119130f7530cff3089a30fed3127231119311a030c9630e1c309e43149d30ea33121830c2d3121830d6830cc330e3a309e4309d5312f930dfe30af230af230b013156f30b1f30cc330d1d30dd130a5c30b883080430af230dc2306e730ba630c8730cb430c4b31038309f330c3c309b730e6730ec130b97303bd30ae330c1e30da43081330b103093f30ae330ad43093f305703075030bf13098a30a3e30a4d307413046230c87309033085e30309306ba3067e301fb3084f30ac530999304cb306243057f305f7303ea3042630ab630372308a9308b830309304bc30a2f30543305e830b1f3068d300de30516305bb303bd303cc30624300c03014730bd3301293079b303f9303f93002a306f6
    x23 3255 ?_ ?_
  · decide +kernel
  let x24 : ℕ :=
    x23 * 0x7b7710ad84c140279dcb5afd186d8bbf2e7a69be9bb93ca6258afb3e37af367b89601d8276cc8802a5e9adf6b7f5fe28279accd72c66dc4e80773bc56f237af6f23eea936a211f1224895f60743c7af85898e0331120cffbcbe77973d61f117a0b7dddab469dab838a171de115f4b17d6ff71318af1b0dd376d5608d018145b5aaa514eb5ad8b15c418c883d0bbc0aa7782296f14168c7bf053c73fe73dda0371ca6e629e3e6c928c887b49b43e9062b5b0be5b511e5dbcc58e9743f05c324d422e1b1e54ce6fba0ddfb096ead78f90edd179c056f601ba54c4a141e2ac83c3380eef68da27f732994e9cb2f518c6bf4bd2583fa6bdc8a8063c95588583bb2f373f95e34086aa522e02b5a3f33ca4f6ca172233ddf5b4b59cec55f3c2c39ab1016b5a441855461f7516231c0f326b415f2d9329cd890dc90708e519e89d1bcd6accce2d6d82c191bb1849b104ae7360589ac12d09395726f147e76274983d02781e776fe087937cd7bae0525b1432afb956d7b7a8fa2814a86ddc1083afe9876bd107a571bdccf747ae14ad23a5b90dc5a192e50d6a3b2c2e59df626b24c9acbb04596c060ac56bf86f143c616980a4efe1b2e606fecf15ee71370530dea9a9f45198abdac8dcaa374383f50d81315e6e7cfc5bb429e42132c45af195e8e11649aaba16721ddee12808860722e94da51450bb8d61d02a4ee56e51c712b910dac9abba58c39f092e1d35d2040c47888b6c304987323ddb59558c03979c988dc8a2b2fec3abbab0bd6599c29500b569decefea21d7231d492486d3bff7e7950da1e5c441dc35a8a693e2bf4a9c1dcc319e9be09b1b7ea4d8404dadb9b9d966a2a680d7e72b41e237206b9db14f166e27c149146574ce471dbcc0f43b94d40aaeef5553a804c80cd9bef9f4f6847775d3f247af29eb03b623a78728a752e792a480000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 15 320 x23
    0x34e6334e9f3517e351243507f3525034d463584a355a734fe93483c353c734ef934cdd3507034f26350703484b357b435223350f734cce349ef356a634b5734a3a34d3734fad347a6348c334d1934e4534a0d34bb134a1c34ecc34c4734ecc349d134f80348783475b34c5634a7634a85348b434dfa34d7334d3734bb134dfa34e5434e9f34ad03491d3493b34bb1349b334f2634afd3493b349c234c8334d37347b53457b34a49347c4348c33448b34ca134cb0343b9349863464d345213459934b843485a34cdd3459934053348ff349863423334ebd3480034f26349863463e343b934689344c7348e13481e3427e34530348a5346b63471f3419d342c9341163425133ff93435f3478834314345b73424234bde3444034080345b733f09348f03437d340da33e5533ebe3444f3408f33e28343aa343aa34440341f7342c933edc344a9344133400834062342d833e4634008344f433d92342e733f90340623427e33dec3428d3439b33fbd33d4733e913437d341ac33d29341bb33d1a33fcc33f9f33f6333e19339b43406233cfc341d933d3833efa340ad33f1833a1d33e463386a3422433a0e33d29339a533f54338c43394b33f5433a5933ad13397833d2933c7533cfc33a1d33ca2336f33365d336b733a5933bd033a3b33a2c338f13377a33bee33c84337e333b943392d33b493354f339c333a3b33aef3375c33ab3336b733a9533bb233333337203348c33b2b338793374d33da13394b33a5933540337983386a3346e33612336303374d3356d33225332e83349b333ab332ac3384c32dde33054330cc33897333ab338d3335c73363f332ca332d932faf331533349b332bb3366c32a783318f334323306332e1a3311733333334d7334d733243333f6333333309f3364e3345f333243377a331ad336993309f33225331bc32fbe3355e339b43359a32f37335c73360332f37330183309032f6432bc232d1b32ae132dcf3322532f9132d3932ded330cc32e3833315330ae32c0d32bd132bd132dc032da232b9532b7732a5a32a5a32d7532edd32d7532ba432e7432ded32b3b32c6732c1c329d3325f53298832f1932c6732c2b32d0c3273032c2b328023291f
    x24 2935 ?_ ?_
  · decide +kernel
  let x25 : ℕ :=
    x24 * 0x1232c6e754c96e9811b28461e8535e5f53269df958cc0d66c25e540e77fd34166d2c1ad44e8f163ac3ca4f23cb4447713d4eaa7928234b060e49a6bada2c10bdf4acc35964dced48c191d64228ba60f4260985433689e34ddb6b89a9a25a2c415c3ae81687471f9c45d1da6e67949e26b5850b8e0bc9ef95b3ac4c39c1ccb8dc0844bdd25813f046c9cb712016bd68d26e995c39a3badbdc9ff91b62c776a78e613ea16a3957932a5292f4b339e4d16401cb55a1cd5f07440d0b7fec24d5c44c3932b200ed180bf9ac18bf861f1f0463843ae21563295f9961d5c1de6b24fecdc3f838c7b0d53c480615128e30201791cf61d12529e9ab9b8764f71b2340e4a75e69f43df8f6ab26fddc990cf83c0f273f6266d058854795a13d1bc52c1dac3da1640742bb4e83cc0643a1486227e807d4ab24acdddefb9ef78266098c21ba3a293747ffb30a960757c5dfef4b4e97cbbb2db76d88bbc229b3935aab2d83e25ce7587108a568100b44df4d0df02accf457f683aedecaf490ccbdaba4dbb6bcf8d38d6d27db89b31dc61192b88ce2b5d03a4a041fcf8744764cfa01ce523e84a64c4f86cd22894511da70a968234ed1ef294881289a2a935590c3e44b431b512109c2b63d75b4366510d574dd7095a3f55cdd76911e35f753173dc78477f9a13c24fae1d9374baea1ab67887c0c0352fcfedad82836de6dbf915498473bb660db3e819e40fd74c6e11378222bf9973b5a10d8c2cff5429d9a3363e5c63cf87b4781ef50f250d440dc0da7a9ee8c854b8321964d9ae53a73796398a4a31f3c52de68a4080ed98b918fceae2241ed6f30f36e87627fc250b46af3159ccb6bd233352549163b4f39f2e4d2afbfc14cd2407bb8e8dd0028be43dfeb5c7f5e1254e6fd64b5f23810b1a41c57501cc13a58fa0ceaf111b919e00b1426e428412466a800000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 15 320 x24
    0x37a64379fb3744c3763b37fb93717c37b2737965379ec37983375b4379fb37abe378a237dd9377a3374c4379563768637afa378ed379fb370aa3736b372b73750f372d53797437a733753c3755a36d353772b37500375a537a463715e377943756936f243711336e433730237041379a136d62370413742e376c236dad36c9f37203370aa3719a373e33720336b193759636a9236e25372b736ff6373d4370503720336e8e3768636e433702336d8036f7e36beb3709b36afb3684936beb36f6f36d8036f6f36e433702336a5636aec36c18371b83736b372b736f333727b36b0a370c836b82369a23695736f8d36cdb36aa13694836d1736a9236beb36ccc36b8236cdb36b913663c36ace36e3436c54368d036a7436e5236d53368a336b5536cae3698436e1636a29367d1368943688536ace36add36beb36579367e036abf367953674a3660f3654c366783692a36579368763647a36786367a43647a369ed364e336d44363e43663c36b5536b0a365d3365c436939361f5368ee36aec365a636a0b36ace3628b366ff364203683a36a383616e3658836330365f136876365d336a743646b35f9d365793658835e713633f3676836150360ab3642035b3835d093616e360f63624f366e13590d362a936498360ba36033365b53603335ebc35e71362133640235ca035e7135df935f703624f35f9d3601535c8235f6135acf3653d35f343616e35f703593a3597635df935d0935d2735b2935cdc35f0735c55361e635a2a3582c35a4835bb035b923618c361413613235dea35b923599435ddb35ab1359df35d453612335f7f35bec3590d35bdd3606f359d035e533571e35b7435877358b335a5735c5535c6435e9e35afc35ddb3594935a5735bfb3581d35a5735afc356d335bb035acf3589535c4635ceb35520358fe3592b35ac0355b635b9235868355203566a3581d35a4835007357e13552035aed355b63591c353c735aed3518d3580e357ff353a935796354c6354e43527d355023593a351f63570f354a8355a7357f035589357a535223356a63549934fe934afd3537c357003536d3518d352d73537c34cec351ba34f3534e183544e34c293544e3518d35106
    x25 2615 ?_ ?_
  · decide +kernel
  let x26 : ℕ :=
    x25 * 0x1e43dfc91c3187343ca0b7a67ac212aa8a1663481bbf93899ecc5d0138d07c0cbd91bd5301e98b56c013889789be60218b5efbd135e521b8586bbcf54f9c5db4dd578ca038a77d094cdb2f89d4928185c137adca98cc56ff8e2a7c47c2296df0edc144b35cb2b48521e95e633aea5948926af5e68c67e6025b5f6504d46adb17c123bb86bc1ef6718bc77805f55d5b7070e8413938b41e130b73635182393f1a600d21d44d1e9d1a435051e3ddba67fa7cfa82a01ccb062b481936dc8970870658aaa9fa38bc41ace246d579958b3b7dd0126ced74fa46965457dbe87d4bb7811068a3b1d5230a7fffaf854a1bf06204dfcb786755a7c3854557ad5a9281c2baacf02678a3752649d2fb845041adc6d6e1170883ed6eb6488d38717d522014616e5e93c166b9b1e5688184813a4ab0a83af8ef6f8e4798fa749a9a14495e06b1f2dd6c0b3d2a0f847d2ad93344671fbeacebced3713a90dbe8b419a939dd039f1492fe3f3bfba36ed4e4f5606bb6e834daa829285745029145a5deb7ebf1e51cf63d62fefe2ed6329eb3a7c74bdc71399f67cdf34dfc925a5a763447fe9b0a0c992f94620bbf1931d590e62270bae01e502a4f81f964b65b9b581ec9b982d23897216fad486a429cb7d6609b7d5dff8608a0fd3780bcd278e6d32f2d1aa8e13d0e8ecee01bd0d4a66627e9b76581a479355381c72b0609d877a9194e8a05781359945d1501358d0f4c6e2881a58ba117715b909c54de3132f6676d193210808d5695e9876a94275a652c5f10008022def2a473f495c3d149257f42bd9baf3eef11f09e23df4bd4bf0e36a8d2949fc8a827d719dc182d4d9770bdd0a2655cd2398943b15e92aaec4fa244a1197255922090910b119b36a5b86b7700972e07bf3976c99685b1feb794d98715305fc70e12788729cdcd7eebf872e6e9f2dc4d2f90cd500000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 16 320 x25
    0x39fe439f5d3a00239a5339f8a399ae3a0d43a03e3a65639f5d39f6c39f7b39e8b3a0e3399543a11f3a27839b9d39a7139e4f39b7f39d9b39e0439be839fc639daa3a1013a2f0396573a08939a9e3986439b34398cd39b6139a5339a5339fb73a06b39a44395a339bca3961b39c8d39fd5398fa3998139b4339ae939e4f398af3997239bf739f3f3982839c4239be839666397b039d5f39c333945938f7c397383988239d0539495398fa394a439b9d39792392b53998139648395c1399f9394a43960c39b7f3958539d9b3965738ee6395493924c3978338cbb39459398a039459396843961b394ef3942c3962a392793944a398733992739657390a838e14397833994539819390b73944a391893934b3914d3944a395ee3933c397bf393b4391b6396fc3912f38d8d3953a3953a39783396fc397473917a3989138f9a38eaa390d53960c38b26396843947738d8d38d7e392013956738f4038c9d38ff43914d38adb38d60393873928838dc939477390f338c7038ee638d513909938fa938c3438e413905d38a6338dd8389cd38e503917a38c703917a387fc38e1438d0638e4138d51389be38b5338dd8388b038acc388dd389eb388fb389eb3852c387de38c8e38b8f38bad38595387ed3892838adb3879338c9d38c523880b38be938aae3866738a36385863852c38f4038c2538b08382e33890a383d338a183869438676384d2386a3385e0388563879338964381e43805e3845a3880b3852c3845a3847838784387933851d384a5387483843c37c8f3813f3807c381a83834c381213852c383a6386ee38883387c03826b384e138199382a737fb93814e381a83834c381123824d387843841e384a537c083814e3833d3802237f50381e437c623823e37f5f3791a376b3382203802237cf83809a37cbc3808b37f323845a37d2537f2338013384ff37c9e3837937f8c3836a37bea37cda37faa37f2337ed837c71378fc37c9e381f337b813835b37e15378b137b90378fc37bf937d4337ec937dd937dd937f9b37b09375b437b183804037dca378fc37d8e37aeb37d8e37fe637a5537fb937b54379fb379a1378c037bea37b543804f37f7d37c713782a37b5437956
    x26 2295 ?_ ?_
  · decide +kernel
  let x27 : ℕ :=
    x26 * 0x1518f8e34cd12af2e254b1a4af08e1c7f0c6b245debd00e93cb0ca48b1891a0b61887c8a7b46efb6dfd9dc31cd949a23930647138acb4d83d0b83a093a8390d7bfc86875776abaf22993459e61cb40fb7fca923494877666394c4c431781309b502c3d5dd1028d943f7bbe97fbc0be9cac239ed89d2052acc65f9c376782a203ca08b28c330937d757136849b66fd5b1a4c5d9de753bea66df9c3fc3ff4677f3deb7a3d8c1cd072ca572d6d7537f7f84697d4fe3f861f0b8e7fd024dcb300ffa500d04fc544c79bbedb71120d05f464dfa94161a0342afb2666cb166a6f1ebb2974c1d3bdf5e6f627db17a50d76099a53e8b465d62ee2b52fe421f98b46ca2d3b1611e646af875c162afa55d4b369ed306dca96f6e122bc0d7ad6c08e221ab3b36ee18517e09415ca3d0d9b178eaeaa42bf3909048d69bb89516a3c7f7d477d37323d8c3fe72150ae5c32e0a3d44b697a010a4335798a95923a703d7dfea45a3334dd08717843c618acc902ab5895c7992769b0e8aa2698179891d7a357a44e68b7926b79effe2be1b2ab7109afdcb8cbb16f11e7cd8ace9725aa39908549479bee46be9ad77d774bf95952e345fcf95359401260f1b7619bb2119a998d5c7e5aa5e71b72962f68384eeffb68a7bdbf62cd900cfc1d1c4e04a35a65e52d2c7b4520a763de8c0839a06fbc0e7aa6a26c93a7f79a45ccf58d2e2abffd8f3da1108213d01e11d0d7d45f0d6dda0e999de90752133905b48b2e4527d15bbc42eec9258cc47ee5f0b2a23a1435b21bc1a5df1538971908a3558745991b69a54947511639ea0e9cd5083a3ce5ceff80eec24d819674ddbcdfdcadd8b60ad28a7114ca6d8479f6ff09a7e3151dc3a1293927998f6ee126b11aa3e0be2f68fe0b61675a33758f58ff4d27d6a0ff17a98f558cf2ba2d8c8e0b5d97bec8c66060738c248c314a5000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 16 320 x26
    0x3cb223c6543c6723c2763c9d83ca6e3c97e3ca8c3bf4c3ce2e3c6cc3c2fd3c7443c5823c7083c87f3c30c3c89d3c9f63cb9a3c3de3bf013c5553c5373c6543c8253c4653c5cd3c4b03c3ed3c22b3c22b3c5193c20d3c4923c1863c3933c4653c5be3c0b43c4ec3beb63c6273bcb83bfe23bd5d3b9703c11d3c0003bcf43c0c33be4d3c2a33c50a3bda83c1953c13b3c2ee3c3933c3c03be6b3c05a3bf4c3c5283c30c3c6633c5dc3baab3bd033bf103bfc43b8e93c1863bd6c3be983b7273b8e93b8f83c3c03c2493c13b3baba3bee33bcf43bd7b3ba423bf013baf63bcf43b42a3c6813b6a03c0e13bd5d3be203bb7d3b7633b7633b8ad3bbe63b7813b5fb3b7ea3b9d93bb143b3df3bea73bd4e3bcb83b5dd3bdc63b3a33baab3bf5b3bc6d3be5c3b42a3b6823b9433bcb83ba9c3b3ee3ba9c3b3ee3bce53b2a43b5473b9433bcb83b8263b5293bcb83bd3f3b4cf3b8ad3b6eb3b8263bc9a3b2fe3b23b3b8443b4ed3b3df3b7723baba3b2fe3b8263ad6d3b0b53b2953b23b3b7273b15a3b6193b4483b6463ae303b8713b1b43b3b23b2e03b7ea3b4843b51a3b22c3af6b3ae8a3b6be3b6463b1d23bbc83af7a3b3943b3a33b5b03b1ff3b4483b24a3b1003b14b3b3673b3ee3b0103b15a3b2b33af203b0013af5c3b6373b21d3b03d3afb63ada93abc93b4393af3e3b03d3b3b23ad5e3ab9c3b2c23b1e13b22c3b8263b6553b4393aea83b4de3ac053ac053b1e13afa73b3763a8633ae4e3a8273ae4e3af113af4d3aa253b10f3acf53ac5f3aeb73ac9b3ab333ad313af6b3a6923a8183af113ac5f3aae83af4d3ad403aa703ac6e3a9623aae83b0103aa8e3a7af3a8633ab333a8363a8bd3a9ad3a8633a43a3a8183a4b23a4763ab8d3aa073a6923aaf73af113a5b13a52a3a4853a1d33a6ce3a4583a9623a6743a5843a2693a5de3a42b3a9533a7a03a7fa3a5483a2693a5663a9f83a34a3ab7e3a5753a7283a8db3a7373a9cb3a2f03a5753a42b3a4583a1973a7fa39a353a27839f7b3a4853a2693a15b3a24b39e1339e223a59339dd73a5393a90839f7b3a2ff3a3d139f123a5933a0113a74639c423a60b3a3c239cab39f6c3a53939af83a16a3a0113a51b39e04
    x27 1975 ?_ ?_
  · decide +kernel
  let x28 : ℕ :=
    x27 * 0x966cd239e180e518ef38539a83cb69c4001d574ad462da8bed191e139f748e41ce4d6d6eec64682512f76f7e4c78ce63930acf4bd1181273b4c591665bcfc270dddbd5399a4bd2274cfb4b177e7a7c2e04ed8a1d5160fc77b77ab3ff3eeac1ee3eb0c784dc45822846fa1f702eaf411ad3f82d725120cb047acf68222f3d5473656c85e24ec4ef1fedf75f2f4ff71150d43e485b15c03b38ae95c1b27005e1f5a201d7b98711cc1dc63f563df43a3b4d9d73b76cb5b81b3770e1832ae376a8d9d0096ebda72eb558658b90460710d34f930ada96db2bdfb5d51b7113090db7483d30153a58024702d5c34ae33cae2ffbe8e11b623c2e929bc24aaf17f06c8e3e2f92043ac9488478b064927344efe8c2722815ab6b3d213638be99999865418fceaa1bdedfcc7a5caa3c840765d07c6848f947f8e06349d094a414fb63ac00d0a95702b855a05bae8bea013b984f1a0b690047798bfb0ce6df67fa44f66e669bf004ebad0863f7173aff00444e3eca58b781788b26a667d775d2acb88a6231ff4144727c8f65bc10375804699053cfd5c20f5d9b33590982a450fccae8d8439f78ffbc93452117c264c95e2daf0777fe070080ff87cdcea45faaae0443c2ce2c3fbc7ef2f3aed5d43350b789a1f9a880988c206e1ccddb3947c6c720577f9478a669765f69a79319cf7a85bfadfae27faa4f25b9c9cd078de1cda482574cda78a9a9be69132bec3c0659d6ea89ff2582002193f06401a3ad5e133df3a29b4b2ddafca211a572d903b4f4372a34f9e682e559304ff6f31e9e62af333f0f655b4c046ef02ef73646e3a0e1dd3ba1d7158a889570b71e550d4b2b9351249931ad4f489084d542223e76fdb7d79434e6251c35ff3bb16f9c8641af3e81d4891a3d7d9cca662bfb27a766e05b121adef23ef1eda5c86b017b654e1f85e1c3f03446c518e5d5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 16 320 x27
    0x3ee593f1563f1dd3eea43f1833efc13f39f3f0483ef493ebf23ec4c3f0fc3eb203efdf3ebf23efb23ec013edc33f0c03e8f53eb4d3ee953eefe3efc13ea993ebd43ee1d3edf03ee953edb43ebb63ea4e3eb203ec793ee0e3edff3e88c3eae43ecd33ed1e3ebf23e69d3e6523eefe3e9b83e2bf3e67f3eefe3eb023e8aa3e6073eb2f3ed003ee4a3e5623e7243e6613e4f93e4633ef763e1de3e8e63e89b3e3af3e4633e2923e3a03e2923eb983efa33e5713e67f3e6343e6f73e3dc3e2ce3e8c83e0fd3e3dc3e7c93e4363e5443e5f83e4f93e5713e2833e49f3e1fc3e6343e02b3e4ae3daa93e5803e5803e4183e4543de873e6d93e0df3e21a3e6ac3de1e3de3c3e5e93e1933dfa43df3b3e4813e0673e5263dad63dde23e6613e12a3db5d3df2c3e2fb3dd883deb43e5533dfef3dc4d3dcf23dc023df773d96e3df3b3e1a23e0b23e2653e11b3dcc53e0df3dfef3e0583e2fb3da403e0a33df2c3e4273e0c13dc3e3ddc43dc3e3d9e63de2d3de1e3dec33e00d3df1d3dc7a3d7703d7163de963dce33dca73d7f73d8063d98c3da313e0ee3e0943da403d7bb3dba83dd883d96e3dfa43daf43d9b93dea53daf43d5f93db303d78e3d8d83d7253dbe43d7f73d9413d79d3d8603da4f3d8e73d8333d6353d9503d3923d5813d7703d7bb3d9f53dad63dfc23d5633deb43cf873d6443d98c3db5d3db303cf693dae53d7613cfb43dc893d7bb3d4643d87e3d6713d2a23d5363d7433d6f83d9c83da133d5093d95f3d6ad3d0fe3d00e3d7d93ce3d3cf4b3d5363cd983da8b3d4463d7d93d7433d2c03d03b3d2fc3cd893d11c3d7163d3383cea63cc213d3473d0ef3d2933d2663d40a3ccf33cbb83cb7c3d2753d1c13d3293cb7c3cc303d0d13ce3d3cdb63d0773d3a13cd3e3cc7b3d8153cd4d3cad73cdc53ce103cc7b3cfb43d2c03cda73ccc63c8e83cc5d3cca83ccd53cef13c7353cc6c3cc7b3ce103d12b3ce1f3c5823cf2d3c8523c9153d0b33ca233cb403cd2f3cae63c9c93cc993c9c93c9f63cd023cb6d3cb9a3cde33cc303ccb73c8bb3cb7c3cb403cf3c3cd203c2493cbe53c79e3cd893ca6e3c6ae3ccf33cc033cec43c6db3c6f93c50a3c9063c5913c6f93c9ab
    x28 1655 ?_ ?_
  · decide +kernel
  let x29 : ℕ :=
    x28 * 0x2bd650eb6274696c1dc0f3556596c15adb0bf9f7d3f0d61d4e265e2bb141a28f33e6c74974724999bbe8cfab1c808f48028089d910d5cbcc3fe99157f2b3f15eb43dfdfe7b059fe886a1fccdb8391a9a11179dabcf392dbbec6bd432eff2ec07a477c9c4c3ed3f23cca513ebc712b6b1b112d7fdfa63243ff5fa572cc971d3bce5c688570cc6c4a8c6fe59fddc16c09777fdb6042d7b5763865abd647e4519e177039cccb92eb9fe6de0ff96648e5a112aa4141611454fe7cd5d3ead13deda531ee2fb9cf9d38c7f58caa6a0613cb4f1322f0c23eebe93e0411462d5f3749b56306dae6c121556b73996decec05c926a794d85c520ac7ca20d58dcd38170d160f904e54965ecb620be9ef71b745253a1de9d4741cc1ba6df332fb80096b1ce5a28498b00302a0b819b010bd24a6cb53c2d49ab45be807267ea25d244a161c9095665ed1e1c785459c0b8f81c9e2782607338e5a0c39d1fd22d10e058ddecac963f7124a152d9244eebf4b363868eaa8d8098fb235c3b89c0c9b5209faf849743e0b2c5193aaa312f25185def7a8f98650db7f38f22ee37d2904ef105e78eed50b2627b2f5f2520e9603051efe8dd8c581832d518b46c3fe5b065217782b912acf46367c1320c76d4c9ce7119f4aa0c074620e4d5dda2b515db727fd3e01df35982ac2667b1e40502972ed90dd91ec49712ccd3b76f3195f602067679f3451ccde6ccb61486645049e5e35bcaf61d53a229bc71568a6872cdfd13f06fe48cb460e6dd1094dbf304bed34a99c4b75e079793cf343c0743860107c180c7d381fc2121017e66760fbb47d9ef9066439342941b3287ff6ceadbb6a16e68089fd9fc538f4ff25ed5f2e00d4c4867e2e067fc4db7118ebd093c0abfb8d98828c8c44cb20dfb6676285ce8ac631d9bc51c4c75a2615ce9aeb9ea501ecc4eedcb020b02356638db3cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 16 320 x28
    0x413d9416044138e4164041a874119041a0f41b0e41b5941bef418b6414604180241415417a84138e41406413ac414c94185c414ab40fec416d64167c418b641541414d8413ca4137f411db40e66415b9414f6418204158c40d58411364102841640413074138e4136141019412444128f415d74125340b9640fa140c0e4116340b0f4129e4109140e2a411db413e84111840d8541451409f240a1f40ce0410be410284108240db2408f340f8340e1b40d1c40a0140d94409b64094d40e4840cfe411bd40a7940a7940cd14092040ac4408b740cfe40bd2412ad40c3b411ea40ae24095c409114083f408f340af140b7840d2b4128f40b2d40fb040cfe4047040b00402f94097a40cfe4103740b9640c3b40bf040be140fa14083040c77409f24076d407c740cb34039e40ca440c8640e2a40ca440c7740c1d40a4c40b78408b74077c4074f408b7407b84041640a8840a7940542402184097a4057e3fedf4069b40164408f3403cb40236406c84095c408d54028140290403cb40650407b84049d4074f402cc404ac4001a4049d407e53fea3405ab3fd864058d405603fefd404d9408c6404ca3ff7540074408c64029f400bf401dc4067d404613feee3fd86400ce4073140236401eb40254401dc401af3fd863fffc404613fcb43fde03fdd1403713fb1f3ffed3fd4a3faf23fce13feee404434039e3fb013f93f3fb103ffcf3fe2b3faa740146400743f7f53faf23f8043fed0400473fc783f8043fa3e3fd3b3f9c63f4533f95d3f77d3fa5c3fa2f3fb1f3f7b93f9f33f9b73fd773f97b3ffde3f7c83fb883f87c3f58e3fb883fbd33fb6a3f84f3fe673f2463f7233f59d3fc1e3f6243f84f3f6d83f7c83fb6a3fd2c3fca53f5703f6f63f5523fa983f1b03f7b93fd2c3fa113f3bd3fa203f3bd3f84f3f5523f2283f6603f93f3f85e3f2643ed783effd3f6333f4263f77d3eb983f9d53ef2b3f3ea3effd3f4e93f1bf3f4083f4e93f7f53ef763f4ad3f58e3edc33f39f3f6ba3f3273f1b03efee3f0c03eba73f0ed3f2373f3633f4cb3f4803f5433f76e3f7e63eed13f39f3f3183eb893ef763efdf3f39f3eeb33ee4a3ee773efee3ee863ef2b3efdf3ec883eaf33f0de
    x29 1335 ?_ ?_
  · decide +kernel
  let x30 : ℕ :=
    x29 * 0x810cd4d4fefdc8a0942d8f7081edd8e87f9e10b1d2bd27725ad83ad73e976b43486e0fe3cc1f12bd20419efbd43c8716fa328535cf02676a0e7214429b20da127d61695dd84e2aef4f2d995037057f4c47d8caa0865e856940e23d7c975f8c23444f3b497850622bbeabb85e1d4b85294878df0797f39d779f3510050d190aba54ca0d96ff5ce1d1ed79ca50348a7c1073466a0dba6d911684f589dcd6e007bc9796375076d6e22bb30a2bf9bd22dd01594d89f41ae5f59ebf205d3d9a0f07261e4c32250dad239b6e3b7c85c2bb972cb0b99d3aed683aec485f8d2e291e2111ca83f69160a02e6c7b24462695b0dc19c941e0ab9aa397eccb485a29d0afd15b7ba5cdf37f05563d6b20444224ec7a5410acbf0bce781b30b33ed49b02c82fedb8116e70b2970611cd11426f349c3b5c181b67f81f79b71e79ab4eaef72061e20538780cae7eb4e4ca189cfcaddef8e3589639ffacccf4d7a87502299362cf607c60196d76d533cb3687e3b5e10ed4a57c58d6bedfbfbf03427fbf058bff1735d5a506a5375b9a0d9087620bc7a8ba41313cbb35c109f5f57567f523a0ec8f417d39e362808510694759319bab0a7842cef7c9c8326461c978f2f93e6cc81604e07ef4d914224770d6a631e2b8c72268414a55843b6021be2c2fc5af316441c6bbdc5e5e93d4ff2a341180bc500baded5884d106a058764d2b7a7b0dccf65cbcba5f7f6782a6c9fcc8616d5f12f583303405e4b55ecd6034aebd8b93909b81109c7e662e3e8345e72f7e285ac0547979a46380d238217ffa2819b86cbb5d72c6bdc7507807cc5baeffa2c83bc76b7e4e90b2682c094e981ef1ee5eeb1fe88c341a913177170c4d6a6b257ada80ad1cf47a43a2c0c5e18f1fab814a3d214f171434c58c4f88923d7d53072c81fd86136ca03bdad7a90872cbf2ad829095930bbe56c205fac0aeb6126bf2862014300000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 16 320 x29
    0x43d8243e4543b7543f4443f9e4396843e634419c43c38444b743cec43dfa443c743d9143f174426e43e4543f354391d43d8243fad43c744402543a2b43bfc4401643a0d4396843c7443e2743d28440bb4384b439a443cdd43fbc438d243bc0437884410643bfc43986439ef43c0b43ac143c0b43bc043a6743c0b438694377943adf43b9343b57438d2435f343f1743701435c64367a43bfc4334143350437f1431ac431d94308043350434d643125432514365c43797435d54344f436f243adf43251431e84358a430f843ac143215436024372e43ab242dbf4339b436894371f437a64353f43cce43b0c4353043341434044362f435b74362f435c642c1b431ca434b84307142c57430cb42f8142e55430da42fbd42f45430f84317f432e742cfc42c5742d6542b76430cb42afe42f814371042f2742a6842d0b430264381e42c4842e734307142f544325142dbf427d442b1c430ad4333242a0e42e5542d0b42e4642e3742f4542d6542f18429d24290f4324242b1c42ac2426e4428d34290f42cb142b9442bc14290f4304442ad14285b42cc042a4a4253142db043035429694283d42c2a4291e42e3742b67428f142cfc429b442ccf4237e42612429ff42a1d42b0d422524292d426d5423e7424c8422d94229d4245f425a941fbe429004272f4245f42a684282e425f4424d74215342a5941d57427a742720420ea424d742801427b6422e84293c423514218f427b64203641eb0423244285b420814245f4286a4229d42216423f641f37428014214441f55426f341eec42225421354208141f19420bd425a9424f5422ca424e64245f420544246e41d4841ffa423d84228e41f914247d4206341c2b41e7441b95420cc425a941b0e41d0c41c3a41e924265d41b2c41f4641e5641efb41988419e2420f941f914210841aff420ea41ac341dc041cfd41c944129e4211741b0e41edd4179941e1a42153417f34182041a69415e641bb34137f41cee41f37416e541a9641fcd417e441da24191041db141d844201841ea141b1d4184d41d934164041c9441c2b41bc24157d41b59417d541d3941a784177b4186b41ae14159b417b7417e441a874167c41ded417f3417e4
    x30 1015 ?_ ?_
  · decide +kernel
  let x31 : ℕ :=
    x30 * 0xfe02b755f200c86c9095ec915b558196032538d53881855a7340da98c03807d8c79dcc16d81a1b012b8f760f01ac4fcda911d273324a9b994af49d0646678ce4d66cc77d4f9b39b1a9d2bc37d992980046ed395eb3e82ee0224e3643ebb072b305d304ae307028f1a213a34ed2e2c8cbe5ce901edc875827c209c7d529413f200e66fee3c9c0c2685d11a8f424f4255cb4c439a951374c35c0885e0660cb801b5391f5a97fbeb3384766b8b95c09510b9dcfaf5880248cfea83db7bfae7f28de2162f2cce09e24c7ab97f56c207842b900f9332f2c4b0a2d245b70f459157c54ae84de97cf39144ddd647a7fe1371070a116c7410059c2b0664e572c7e50817485b681e504b6bb4fcf0602e26a777cd5139a74dfc01b6c10774c2a3a3784983f6174560faffc40f495ed57af3c93275316a7583a3c21909cbaea4e56f924c5f779dc7b00712b7484abcc41dc6061038161f99f01ae7a959887816dd7f6eb4b682d2f7824b55564a1bbc634eb5dc0d3c7da498104bd90174559d0a4005df8570c5502aaa77582acd632a1f767cc1cf6d168e01801d9cc9822af604059f588d4d9afdedd6422fdf4a3f9f4f139612c31f1179027e5b9cac973ca1e419c722427395f74a06cff4a5fc9860511883ba22f098468dd232e05c3d56e81f401f69fdff48d9b8ef68bfc8a44e0eeb12c39d2d4b6977852c874b33568a4e03d15f62a66194dd42ce525f3ef72e38d99418430e09590108889b8223bd1a59a0170e073bfcbeb25b006e174baf8c4390f386bb31e5e41e678ae846e4a152951ba8261c2dfefeab67cd0ea164a0ac6b2b3714e57ed3478274f11ddddcbe8cd0e350a7f520ea29393da40d64f5e599edf70aa7777463a6691adf7f3057dadddc2c96691bdda1bd629c9ff2a924b5f6b4ea81ff2187c225e3b2929ab91822441458a6b76d29ce19d16c8f0f41a748001c1eb6984ddecf00000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 16 320 x30
    0x4628a46b54463e3461e546686468de466ef466c246aeb461134643d4624e46884466c245d26463984646a46212464c445f9c469474632f463c5462994682a4646a466b3462e446122463f24653c4623f45f06468844662c465d24602345e164672b466c24628a464d3464d345fab45ebb45fe74630245cdb462d54685745ed94613145cf94632045f2445e9d4616d45dad4633e45d3545cdb45a1a461044628a4634d45ed94608c461a9459de45b82459c045c2745a3845eca4628a45beb45c2745e8e458c14657845a92458b24581c45a83458a345b2845a7445b4645e164573b455c445d2645dda45b1945ba045ef74594845d6245c364581c4562d45f42461404555b457b345d35458c145cdb45baf458df454b645669454a746005459b145add458df45489451c845e344518c4547a4584945bfa457954506f4583a45bbe45ace45aec4517d458fd452f4458d0452b8456964517d453f34533f45abf4586745b0a45696458d04537b456d2458df450f6458584524f45c45451aa455a644cfa4524f44f524582b4584945489451c84519b452c744ebc455014534e44f34456784544d456a544d18450d8455c44501544a934554c453a844fe84533f44ca04562d44ba1451b94574a44d634522244d6344e4444f7f44e354516e44f6144f614547a44c5544f9d4519b44ef84530344e3544bec4551f4484a44e5344e0844e8f44e35449a344d904471e44d18451f5448e0449d044c9144caf448e044acf44acf44d9f4497644b0b44ade446f144b74448fe44d36447874498544d7244b8344d27448684509c44787443c7448d1449854484a44868447f044a48447d244fd94415144ab144bdd443c7449494461f4473c449d044eda448ef4475a449c1440344464c449c144ade44a66444f3448b3445a744304444124453e4483b44859446c443ecc4436d44ead442e6445c54425f43f714427d4459843ca1446974483b447e1441e7447e144697443d643fbc43f53441ab43ebd4493a43fbc4405244403443404434043f9e443c7445204438b43afd43f714408e4450243e8143f4443bde44061441e74416f43fcb445984422343b394434f4409d447a5447a5438a544412
    x31 695 ?_ ?_
  · decide +kernel
  let x32 : ℕ :=
    x31 * 0x14bde5d30063dd024970044bf25444c78ecc40e684db2f40b5f397c5f75410d93e6c86d6bf518935fd32eff2910cd29ea8563962b15d90f6e9fead2336657207c092b01c8dfe91fc921a18a9b3244c2a802006249e7c8d9f7e29fb345f5742b6686838c0b9dded0f007d692c69a52fa7a60342f87e5451e27fa90ac5a74691d3dcfc397b3c7615ec389f4e0ca697943f3388dbba3dd6464f996cdccf9777067b22039c247a71259d1d19490258762f20ad29e7257501ae05f35ea07831f8c39e055e8bb5ef312b1e73c24935d9a47c1581cff3850c5a101c69eb5bfb1e2ccd24bbeb1f0cd176af07a7bb6e948e97cd90efd9020745622838dc04c99da7cdd4be72abca8a0d79833413c4de12e43eeca930f0da96cbda059eac6f3fd985e0bd2b2e32b0243d2a4277ae9259ac04401c3b998cd77840f64717a0927ed42cb46f53cb616db96fdfb4678d3eafd85f07a786a4fedb69de824c13cac098a41f026d4135ff4c10adc0582789ee4231246cf73117d50c6837fdb4dad58fe1ffc26feec44e25cef8d3f04e2174941aeb9c626b09625230c4480dbafb1c780c12c2eac90b5e470cfc77db220e84b86ca6704b2c9bf6b3217a9cb8a97c245f958a8e7e6d40cf54716f5da77fcc26197b4061dc28139cb1e12c959cd051050e8a000cc006653a978657c23b503efb16fc04ad1d3019e6bc26deeab982897eb426ca619d119398a9dc35cbb8371f0abb9b93d125e682dac6703cfb160c575f7a5dee1ca403189ab772a628feb89a1e488368989ca91baf733ef391e805de641c9cdbf93053f411b7ceba35651c68e8a47c073dfebc236b0f4d9fe4f38acc178c75fff2b4616fb6ce28d6ea503c21d3e41e141f418626c071bb05c0d414ae17b02a9f8d196b93c49bff1a82fad69df1de32de04396d9212af36430f39bbe2bda8aff24cc5a985231851747ace7d71ff699cbccfe22220000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 16 320 x31
    0x4902f48c6f48c7e48bca48d2348fe4493d1495cf4934a48bac484b34860c49629488dc48d05487ce4916a48e8b48c334880a48e9a48ed64904d48a8f4918848d324834b48a3548eb848aad4832d489f948bac4855848bd948b6148d5f489904869348b3448d2348abc487bf486a2483f048a5348d32484a44876548873488dc48b614871a488914897248a35487a1489454830048a08482a64843b48837486b148a71486cf4815c487a148972487474871a485ee48a4448af8487dd484684860c48300484a447eb9483d24840e483004804e4896348c5147f5e4826a4840e486b148297480c64811147cca4823d48099488374833c4852b4828847e144846848288481c5482a64837847bda480b7484d148210483e14818947f13486ed483d2480e4484e04833c4823d479eb4823d482974822e4870b47dd847e144821047e6e47d9c47de7482d3482a647df64861b47be9480f348486480b7480034805d47dc947eb947b1747f4f47a9047b7147d0647a9f478ce47ff44844a47d7e47e9b47a9f47c61479eb47b35479914814d479be479dc47af947a0947b6247bf847adb47b084792847c2547a81477de472f2479af47469480214763a47595477664735b47d8d478bf477394790a478ec47de747b1747cca4727a47b534727a4751d4767647757477a24727a4763a4751d4740f4725c4714e47946471e4472c5473c4477de470a9476944790a473a647dd8474964792847469470f44785646f144723e46f50476df4745a4758647199470b847022470f446d16475594725c4771b470d646f234684846f6e477ed46d164791946faa4735b4709a4713047130472114722f47004475fe4706d476764731f46f504704046f3246fc84745a472b6472f24758646bdb46b094734c4686646bcc46cda471b746c8f4743c46b5446c8046dac46a2846e5146cad46d4346bbd46f7d46c1746df7466a446d614661d471c64691a46785464974712146c35468b1464e246875472024691a46d6146848467ee468cf46e15469a14668646cda46c8f468a246a9146b3646d0746c354648846299465b446dbb469ce46677465d246389469fb4681b466ef4673a46c8f464d346992468c0
    x32 375 ?_ ?_
  · decide +kernel
  let x33 : ℕ :=
    x32 * 0x15e4d0af78931385b9960b68520219de27fb3afeb67b6ef9afba068a98fb70624460cbfdad7ea9794ce89871c0dc6d1214be8e4e3a8a7f1bb1e62948dd92946649e4f4d10ca92b7e958e044f5956142d99d5482bb9011eadaabd5ead9da1b2cda0c0412a997b27d63fb7e85096f5672cb752697474ea7112368aba51c05061a6fa91bbcb95f19cc004775a51433f9424ea8c7092b455df139feb2753a92b0703189ac50498622c8583d74da9c8d2a72c93457daeaae765f384911b36fccec6a67914f15b630c0c8244d588daf36225b0397fa4d8a503b78d63996ecf8b8365d17ecfab5f32d23990e366912390a1b61954b0a4a5a1174dbf3ade5a6d55ede5303734e7d49b38fea4143c41f54787c2e6e0158ae4201886b6e19f593c2467e06d4f3fd2a3aa10dce05ff8a16110f64c614b75586420a3113c550459b0050d1c446e19237e0965bb4c1d73949f85369a6ef2fd982d696e333d9cd67b36d71f3e76fa26a5385e4c540640efd69096305c8411d92b49aeb2f2fd410e1bb1bbd2c492bd3efd8fdc77932e4208c30a43891cda5f2c9783ca3b8307af78a9f633a699584d435421efb3b31b8ff2921bb11e0bb9c0a467b818266efd175c3c65ba061818a0175c54886c1fa720fc95acd4638f875b2566c0ce35e01eaf79b784eab3313bfbba6c57305127d952d817b08e3461772e0fa94bc80461849ef3357da9d8f86c5b7eaabfbc478978bb29e671ff3e1b0e6d5aa72cd67c6554af9aa4c0bcc9c708d10d08f82bfecba67885924da229908f6ba1b5d0a225903c9993cd736b8f2266203589ae5315f28a5b4e8290f94fabfa9192690038dd493bbbecd6ef2b96c4812d931f5c2819d6ff07883b41e33d30b0e723930f9a3da9e3fe1f0d9fe7e6047ce46aa48270707410bc3e555b088b5cdfd438af58cb79d0fe7e9e44ae11abe32b0f9c3b0905cb6f6de5be2820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_hex 16 320 x32
    0x4b3fc4b7444af794b9154ba144af6a4b5734bb404b5914b6f94b8434b30c4add54b1684b1c24b3484acb84bf874b7174b0c34b3934ba054b4ec4b5284b7174b40b4bb404b9154b87f4b2ee4b2944af104b5284b0e14bb4f4b8164b7354b5a04b3a24b6364b5be4b4654b4564b6814b3de4b1b34ad124b2d04ae894b0004b69f4b05a4b0e14b32a4b0f04b31b4af3d4ae7a4adc64b4924afa64b3844ac044b4294b2c14ae6b4a8354ae3e4ae894a9254aa604ae2f4aad84ae984a79f4ad4e4aec54b22b4ac044aea74ac224aca94b12c4ae894b1d14af1f4afc44ad994ac044b03c4ae4d4b3574ae204a9344b21c4abf54b3664b11d4a6cd4ab7d4af104a9254a9614a5bf4ad4e4ae4d4ab6e4a8714a8534a51a4a8354a4394a9d94a6914a7cc4aa424aa7e4ab054aaba4a6644a65549f894a8bc4aaba4a5ec4a98e4a8804ab324a51a4a15a4a6554a15a4a7ae4a7904a0f14a9bb4aae74a2774a6194a8534aa6f4a8e94a99d4a3d04a2b34a1004a9614a7454a8cb4a40c4a51a49e034a1b44ab144a7814ab504a7db4a5474a14b4a9524a31c49e994a0884a5a149ff24a5b04a6644a2ef4a59249dc74a49349ea84a4574a3944a45749ed54a1e149e7b4a5a14a0014a2c249bf64a34949db84a4844a7cc4a03d49a7049d5e49d4f4a24a4a36749a9d49d4049e994a2d14a04c49ee449bab4a7ae4a5924a42a49c8c49f204a31c49d7c49b0649ed54a04c49f1149b4249b9c4a6284a04c4a1d249ea849eb749cd7499714a01f497fa49b6049fc54a64649bba49c504985449d2249d4f49d04498274964749b5149c234a13c499bc4989f498364942b4992649b8d4960b49c234991749ce649836492874948549f7a49782497be498f9497dc49bd8491014944949629498ae497fa492e1497cd498f949854499da4921e493c2492b4493fe491b54956649bc948f6c498274915b4945849a8e497eb49d5e4941c49773490a74920f49be7493d14928749011492c34912e4924b498904906b49c5f4941c493e048f8a48bf748ee548ef448e40492874930e491f1494df48f1248dc848e0448a5349200490e348c60488fa491b548daa49200492b448b614939548a5348d14491e2
    x33 55 ?_ ?_
  · decide +kernel
  let x34 : ℕ :=
    x33 * 0xa1ce0146806b60b9598e4bd9f81679f5e08d657944267867dcf33a9166b4544af2c1b436dcab1eaa678c5e5107548734968569d0f6e487eded03f738942086b80902cc2894973001404181be1cf6cfe349ee92251545518d2fa0ba87ce7f3eb5c2a1dbf97bfa6f66c7f18686e77030d1b228f1fd3bec620000000000000
  refine prepend_hex 16 55 x33
    0x4c1854bef14b7f84c2394c2ed4ba7d4bda74bdd44c1b24b9064be6a4bb4f4c0774c2934bf874b7444b4384baaa4c02c4bd204b9ab4b5464bc3f4bd114b9154bb5e4ba144bcc64bc124bbe54b8ca4b8704b8bb4ba8c4bd204b2674b8344b88e4c1584ba7d4ba9b4bbc74b8bb4ba324bf5a4bcf34bb224b5194b6274bc214bd3e4bb7c4b7444be3d4b537
    x34 0 ?_ ?_
  · decide +kernel
  exact trivial_path _ _

-- Path data from @PythonProgrammer77.
-- https://github.com/PythonProgrammer77/open-math-agents/blob/23756ba05bdfe5136a9f99e26f123fefb549c955/supplements/2026-12-28/harshad/b17.path
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem survives_17 :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ i < 1473, 2 ≤ digitSum 17 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 17 (a (i + 1)) := by
  let x1 : ℕ :=
    0x276e2f8b7db486f196086c0c395311f04b545243600d89728cc883ae199709983bb5e84d6e16f80649a77e7eec7e5a9877f1e839c6384fb719e135adbbbae4ee49db04fec36d4b4d383d9e2e1ed71771ba05c387bffbad8858359711f99cc1d9da26b17ce09383cacd58086b29e5b3d0db974e47293f4f970cf6220c257b667fe1867325df2349d61c7b8a5286d5f3ae42ccff4f2cde9bb17cbae8407262edbfa27b1853b24c0be14ed0609410baa3606384262f4a2926e348ac1aa0cf491034b1116ee0fc82805eec3b9dc67fdd2656a7c7c1e0af82993c6d3c53829a8b4ef85c8fb7550ac66230a173c2cf8afd4458220c3592d975fbd38e865e97484d2690297f22db6a4b7be00956aabdd64e9b057d2b76f6d3656ae9b1f84b52c5ece87bb0549fa4823e3b7204d15a998d0a32d71e5019e37b2ea452f0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 17) (by decide : 17 ^ 3 ≤ 8192)
    (by decide : 8192 = 2 ^ 13) 11 400 1
    0x021a00218002220021e0021f002270021d002180021c002120021a00211002050021a002040021400206001ff002000021400202001fa00201001fe0020f001fa001f000202001f000205001f5001ed001e5001f7001f4001e1001f3001e5001e0001ea001d7001e6001e0001d9001e4001d9001dd001cf001d0001d9001d4001db001d1001b8001ce001c9001ca001d0001c8001b5001c9001c0001cc001b8001ca001b3001c4001af001c7001b3001b1001b6001b0001ae001b0001ac001a8001a3001aa001a4001ab001b1001a9001a6001ae00193001a0001a7001a10018d0019d00194001a0001a3001920019a0018f0018d0019c001880017e00181001820017d00180001840018b001750016d001710016e00178001700016500173001700016400164001700017900169001660016d0016c001650015d0015c00163001580015f0015700158001510014f00140001660014d001510014f00147001470014f00148001470014700149001530013e001440013e00147001320013a001460013800131001420013d001330012c0012e001370012b00125001220011f0012d0011d0012100123001220010f001200011f0010e0011c0011f00118001220010c0011800116001100011000104001090010e0010b000fd0010a0010000100001010010f0010000103000f9000ff000f900104000f800101000ec000ea000f2000f0000ec000ea000ea000e4000e4000ec000dc000da000e4000e3000db000e0000e1000da000d8000d3000d2000d0000cf000d9000cf000cf000d4000cd000cb000cf000c9000c4000ca000c5000c2000c4000c0000c6000b1000bb000b1000b1000b4000bb000b5000bb000bc000af000a6000aa000aa000b0000b3000b0000a6000ad000a5000a3000a5000a20009a0009e0009f0009b0009e0009d000a70009f00092000910008c0009a00090000950008d0008c00088000850008a00086000850008100087000830007c000800007c000800007600072000790007900071000730006d000700006c0006d0006f0006600068000720006a0006600063000650006c00064000600005e00069000550005c0005d0005e000600005600056000570004d0005700058000520004b000510004d0004c0004d0004a0004b0004000049000480003e0004200041000460003e0003f000380003a00036000370003b00031000350002f0003800031000300002e0002e0002f000270002d0002400027000260002400020000220001f0002100020000190001b0001c000190001b0001600015000160001a000140001300019000110001000010000120000e0000e0000b0000b0000b000090000800006000080000700006000040000500003000020000200001e00009
    x1 1073 ?_ ?_
  · decide +kernel
  let x2 : ℕ :=
    x1 * 0xc087cac0ea6a447e85ba96f9aff7fc00abb85266b55b1a69e9697bea1b8b07bf51cf1241689a714a4fa9c8507b8b13ce9247701f206f7c842185f2ae3c513233bf593d7df13d615320b0cc723b97c426a3cd1bc2586e73152ebc7dd8426175d0d2a4185ec3facfbe9633e8708a481caab30c05e0283677146371736b6141c45a7a7cebde012c72b7fc21f5ab31c04927a1a200c421e76ff0c2d17d509a39d215f86bf3e99069be631a91ee61ceb1718d7def739e9c518e198348fa6cf804291c80bf825935bca2aaaa9f18f4b3ce4cab6812f302831d0e28d8ebcc8be13d0e1876ea2fe93662444c9d6edc8a3c818b418ae3238f8725303c8d6e56f25cb17069da9f5d4602d7b5ac84ddf3ca17f18ec23546994c32271dbc1a84c35fb40995b97bfc78cf9bee04bc7e5729eb369d4ef00ade40b940a159acf95f73c8194528a3c678966c39219e2c631a6e1ae4e85d4dcc40a1565ead9b822cb126fedf4e571e50c9b6f5b51ff311b0bcecdbe6fe5fbafecae1d1506f20cd61a270927f62a95d8baf979d80d71607a809f2334069366bc17c5b3e28df09d335d297967c549702d2900aa06ef9277812fd2f7eaf9f6b0c032660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 17) (by decide : 17 ^ 3 ≤ 8192)
    (by decide : 8192 = 2 ^ 13) 12 400 x1
    0x04c9004be004c4004d5004b4004c9004a3004b4004a0004bf0049e004b2004bc0048e0049c004a10049c0049d00497004be004ad004a10049b0049900479004920048b00490004a400488004700048a004830048500474004720047f004720048200482004740047d004750047800475004910046c004730046500461004620044d00473004650045e004390045d0045f004560045d0044e0044f0044f004470044f0044200457004320043a0044a0044a004500044400445004490043e0042d0044f0041a0043600432004260043500420004270041800424004190041e004190042a0043500435004110041000408004260040f0041400412004210043100425004130041d00405004040040a0040e0040e00418003f0003f90040200403003f1003f0003fe003e9003dd003f4003d8003e4003dc003f5003e4003e6003dd003ef003ce003cd003ee003e0003e5003df003d1003e1003db003cd003c3003d6003e2003d4003c2003c6003c9003c0003c9003cb003c3003c8003c0003be003bc003b0003a6003c000393003c2003a1003a50039700393003a8003930039300389003970038f0039f0039c0038800389003a60039500393003a50037a003810037c00395003710039d0039e00373003870037d00361003630035e0039a0037d0036a00377003820037900369003830037700370003650037c003720034f003550035f00361003720034c0035c003570035c003540034b0035b003460035b00348003560033a0034b003540034b0034a0033300343003510034000339003310033800337003320032600323003180032c003110032b003230032a0031c00325003100032a0031b003210031e0031b0031000316003170031400317003090032000310003070030e00306003030030c002f80030a002f00030f00300002ff002f5002f500303002f3002f7002f5002ec002ec002d2002e1002fc002e2002f0002e8002f1002f5002d7002d7002db002c8002db002df002c8002c9002da002c9002d3002c8002c2002c8002b6002d1002c0002c9002c5002bf002a9002bd002c8002a2002b0002b4002b1002b9002bd002ae002980029a002ac002aa002ae002a4002ab002ae00284002a90029c002a3002a200295002a3002aa00299002800029e002880029b0028400280002a10027d0029b0029300294002960028e002800027300285002710026f00275002850027400267002740025f002740027a002590025a0026300268002590026e0025c0026d002510025b00262002580024f002480025600254002590025a0023b002460024a002350023f002500023000256002350023d002390024100238002380023600240002390023400227002370022b002380022500214002220
    x2 673 ?_ ?_
  · decide +kernel
  let x3 : ℕ :=
    x2 * 0x55b1c111c89c3c30c37e08dc13c1feb050b8ac11105b92e63042a4c6182b2b2e9219a916e2084f9f09e0be5c214d09f11772a1d9bd98b945aa3785622b0a4a02a8922118fe793490ae1ac3730f4f2b7dabc6250d14da7c5d7bb196e625c71f483adbdf8a89dce44105412e8e22573a97495a3d46f8f9d9cdc1eed1a58cd758a358f0d2621a08351f00f4a05b52b0a005a8a75e423fa32cb6ee81e9d2ff78b8bab7712104749cd6f80c358959c94c55398a419afe9c9b9626b75bed263c0a7171f972813f8e3adae1547466f2cc6a13f161be763920b963cf43b2fc2fd7659a8d9f0d3dd870c48bc57d014ef7059544c32e45f8fdf18c24dcf1d6f8a748a59e241980054df6cfd2db7327bd848031868bedc04d92c860e011863e5b29c1df915bc2dd609cdb35ad8c9d17de86e5f863ca3f261d6bcd76588239458f2d6eb46586d640e1bffce3c73722e41465f6ba4f0c0d60bb8d3d3745e9beb27dc57c015aa95a21bde8ed606b7b847d97c483a3cf87bd8059fcbc0034dfd5c8b0009aeb6a6a67a7f007d4d1c5520edd4304beb529da6f395d9ef28ab53b2ac818f1ff0d6db8dd70460cbf6ba81687c4552042edca36eaea0f714318870bd9d79d216506bbb70a57e3b168e09098b17fed4e907ce514283aaa7d490aa1498b0dc93dc85d1b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 17) (by decide : 17 ^ 3 ≤ 8192)
    (by decide : 8192 = 2 ^ 13) 12 400 x2
    0x0770007720077b0076800798007620075e007580075f0076c0074e0075e0077e0077200763007480074700758007720074b00752007550075a00753007520074b00745007470073f0075b0072300724007340074b007460070300740007260074b007180071f0071e00744007340073e0072e007330071d0071500703007270070600711007260072c0070e007190071a00715007180071d007170070300716007030072b006fe0072d007140071f00704006f70070d006e000709006f4006d7006e0006ae006f9006ea006ec00702006c8006d3006d0006d6006da006d1006e1006d6006f4006d8006d0006d7006b9006cc006c3006ce006d8006c6006d0006b5006af006d2006c8006b4006c4006c2006c5006b7006b1006af006a100689006bd006a4006ad006c7006a1006b4006a7006c60069f0069e006be00693006b00068b006a100681006920069f0068e00699006940068b00693006920067a006840068b0066b0067900654006830068200680006590066e00666006870067400675006690067d0066b0065b00654006500064c00649006710066800639006600064f00669006560064500653006600062900635006500063d00633006430064d00639006490063300633006360065700622006200062f0063900623006280061d0063c0061e00608006220061000610006090061300603005f80060500622006200060800619005fe0061a0060c00621005f0006070060a005f200617005fb005fc005fc005de005f0005e7005fd005f8005f6005dd00607005ea005f0005f0005df005c8005d7005de005dc005dd005d4005b7005e4005c1005d6005d4005bc005d4005de005cb005d3005db005d6005bb005b9005c8005c3005bf005ba0059d0059f00593005ad005c4005b4005af005a9005cb005af0059d005970059c0059b0057d005a8005aa00590005a7005830059f0059d0057e00582005850059a0058b0056c0056b005910058d0057500588005890058300565005680056b0057700557005700056a00570005780058600571005750056d005570057400552005600055e0055a005600055d005450055d0055e0056e0055e005540055100556005400054600546005460054d00546005430053a0054200529005230053800550005500053c005210052d0052d0052e0050b0052600522005120052a005080052000524005160051f005350050c00516004e30050a004ed0051d00519004fc0050b0050500520005030051100502004fb00506004ff00501004e100506004e8004d9004d5004ed004f8004f2004d5004d7004e6004ed004dd004e1004ba004da004cb004cd004d1004e3004c6004ec004e2004de004e3004b7004cb004be004c9004af004c4004bb004a50
    x3 273 ?_ ?_
  · decide +kernel
  let x4 : ℕ :=
    x3 * 0x70c8d88e6bdb1dbb786e10d279d1b8b15c6e9c2c1e8312f3ebb785daf8facc09822ac79d3f8e8d2714db93482af4169c1bdfe3db0b2e514dcc41806fd33538eab8ab8bc650647a32941989aa4d2082de639dffa778be3a5f1900550d773a597d3ef084ccdba8137030c11a2ee6a899044413961af0900bd57aab3b189018a0babad3231e3ad54616113a58b62482f768f13e4362733ac5fe15578b667b52a1aec2d09d3c5d3cbcf63122ffc04d6bb3b32a7d2c3b707a5aafb5942ea5e86828d7626c0f0c8fac0513402a76428ca17f5b08cc987186f485ec9203daa166c9a3e5592cb7181d87f6709b4c6059c3acf4547f229aa209d58ce14c9260c1bd15ed986e659750ea913b62931d9cf6c0b0b51046e74a2fa910d975d01bcb9f1df4036046ee103e7e97d9b05ba67850d4ddd1e624cffd8b22957a60f02748f4bcd26fa843e9c26ddf41a51045918f4d256a1fd56f9686cea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  refine prepend_block (by decide : 1 < 17) (by decide : 17 ^ 3 ≤ 8192)
    (by decide : 8192 = 2 ^ 13) 13 273 x3
    0x09570095f0095500983009690096100948009450096e009520093c0095c0095200931009420094c009670095d0092b009160093c009410094e00937009410096d00930009050093400938009330092e0092900921009060091c0091200930009300091a008e40091c009330092e00927009260091f00912008fd009130090d0090700902008f9008fb008e9008e8008c80091d009040090f008f4008d6008d1008d400909008e2008e2008d2008e8008f9008fa008e2008f0008fc008fc008de008ea008e8008d6008d6008e5008be008de008ce008e2008dc008c0008af008d2008d4008d700897008ad008c900897008c2008cf008ce008c7008b90087d008c4008a8008b800890008c500881008aa0088e0088f008ac0089600890008a50089d008690088000893008a10086e0088f0088f00893008a100883008680086d00859008840089e008660086d00873008750085e0088100861008580087b008610086800868008630087d00875008380087e0084c0084c0087f0086200852008550086f0083f0084000837008320083f008580083f008440083600829008210082900850008140083d00832008250082300842008420084d008190083b0081500821008200082c0082d0081900824008200081d00809007dd00800008100081c007ea007f80082800800007f70080d007ed00809007d9007fe007f8007fc007cc008010080e007f100804007cc007f4007cd007b9007db007ec007e5007d6007ba007bb007e3007e9007db007f3007d8007c6007e2007d8007e5007a6007e7007a9007cd0078a007bb007af007b9007cd007d0007ac007ba007b700797007a3007a2007ac007af0079b007820078c0079800793007b20079000799007a1007a80078f007a80077f0079b007a3007a20078300797007780078600781007ad00793007900077e0077f007800
    x4 0 ?_ ?_
  · decide +kernel
  exact trivial_path _ _

theorem height_7 (h2 : H2) :
    (∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ i < 2046, 2 ≤ digitSum 7 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 7 (a (i + 1))) ∧
    ∀ {a : ℕ → ℕ} {N : ℕ},
      (∀ i < N, 2 ≤ digitSum 7 (a (i + 1)) ∧ a (i + 1) = a i * digitSum 7 (a (i + 1))) →
      a 0 = 1 → N < 2047 := by
  refine ⟨survives_7, ?_⟩
  intro a N h h0
  exact excludes (t := 30) (n := 2047 - 30) (by decide) h h0
    (forced_7 h h0) (h2 7 30 2047 (by decide))

theorem bracket_11 (h3 : H3) :
    ∃ M : ℕ, 8042 < M ∧ ∀ {a : ℕ → ℕ} {N : ℕ},
      (∀ i < N, 2 ≤ digitSum 11 (a (i + 1)) ∧ a (i + 1) = a i * digitSum 11 (a (i + 1))) →
      a 0 = 1 → N < M := by
  obtain ⟨M, hbound⟩ := invariant_height (t := 11) (by decide : 7 ≤ 11)
    (fun {a N} => @forced_11 a N) h3
  obtain ⟨a, h0, h⟩ := survives_11
  exact ⟨M, hbound h h0, @hbound⟩

theorem height_13 (h2 : H2) :
    (∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ i < 3433, 2 ≤ digitSum 13 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 13 (a (i + 1))) ∧
    ∀ {a : ℕ → ℕ} {N : ℕ},
      (∀ i < N, 2 ≤ digitSum 13 (a (i + 1)) ∧ a (i + 1) = a i * digitSum 13 (a (i + 1))) →
      a 0 = 1 → N < 3434 := by
  refine ⟨survives_13, ?_⟩
  intro a N h h0
  exact excludes (t := 25) (n := 3434 - 25) (by decide) h h0
    (forced_13 h h0) (h2 13 25 3434 (by decide))

theorem height_15 (h2 : H2) :
    (∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ i < 2408, 2 ≤ digitSum 15 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 15 (a (i + 1))) ∧
    ∀ {a : ℕ → ℕ} {N : ℕ},
      (∀ i < N, 2 ≤ digitSum 15 (a (i + 1)) ∧ a (i + 1) = a i * digitSum 15 (a (i + 1))) →
      a 0 = 1 → N < 2409 := by
  refine ⟨survives_15, ?_⟩
  intro a N h h0
  exact excludes (t := 28) (n := 2409 - 28) (by decide) h h0
    (forced_15 h h0) (h2 15 28 2409 (by decide))

theorem bracket_16 (h1 : H1) (h4 : H4) :
    ∃ M : ℕ, 10615 < M ∧ ∀ {a : ℕ → ℕ} {N : ℕ},
      (∀ i < N, 2 ≤ digitSum 16 (a (i + 1)) ∧ a (i + 1) = a i * digitSum 16 (a (i + 1))) →
      a 0 = 1 → N < M := by
  obtain ⟨M, hbound⟩ := invariant_height (t := 927) (by decide : 7 ≤ 16)
    (fun {a N} => @forced_16 h1 a N) h4
  obtain ⟨a, h0, h⟩ := survives_16
  exact ⟨M, hbound h h0, @hbound⟩

theorem height_17 (h2 : H2) :
    (∃ a : ℕ → ℕ, a 0 = 1 ∧ ∀ i < 1473, 2 ≤ digitSum 17 (a (i + 1)) ∧
      a (i + 1) = a i * digitSum 17 (a (i + 1))) ∧
    ∀ {a : ℕ → ℕ} {N : ℕ},
      (∀ i < N, 2 ≤ digitSum 17 (a (i + 1)) ∧ a (i + 1) = a i * digitSum 17 (a (i + 1))) →
      a 0 = 1 → N < 1474 := by
  refine ⟨survives_17, ?_⟩
  intro a N h h0
  exact excludes (t := 2) (n := 1474 - 2) (by decide) h h0
    (forced_17 h h0) (h2 17 2 1474 (by decide))

theorem main : H1 → H2 → H3 → H4 → OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 b hb hu h8 h9 h10 h12 h14 h18
  rintro ⟨a, h0, h⟩
  have pref (n : ℕ) : ∀ j < n, 2 ≤ digitSum b (a (j + 1)) ∧
      a (j + 1) = a j * digitSum b (a (j + 1)) :=
    fun j _ => ⟨step_two h j, (h j).2⟩
  have hb' : b = 7 ∨ b = 11 ∨ b = 13 ∨ b = 15 ∨ b = 16 ∨ b = 17 := by omega
  rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (lt_irrefl 2047) ((height_7 h2).2 (pref 2047) h0)
  · obtain ⟨M, _, hbound⟩ := bracket_11 h3
    exact (lt_irrefl M) (hbound (pref M) h0)
  · exact (lt_irrefl 3434) ((height_13 h2).2 (pref 3434) h0)
  · exact (lt_irrefl 2409) ((height_15 h2).2 (pref 2409) h0)
  · obtain ⟨M, _, hbound⟩ := bracket_16 h1 h4
    exact (lt_irrefl M) (hbound (pref M) h0)
  · exact (lt_irrefl 1474) ((height_17 h2).2 (pref 1474) h0)

end OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H1_R2
