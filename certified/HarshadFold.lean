import PackedLanes
namespace HarshadSweep

open Finset OMA.S_harshad_quotient_sequences_from_one_terminate
open OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H1_R2

/-- Replace adjacent base-b digits by their sum in base b². -/
def zipper (b m x : ℕ) :=
  let mask := ((b*b)^m - 1) / (b+1)
  (x &&& mask) + ((x/b) &&& mask)

lemma zipper_next {b w : ℕ} (hb : 1 < b) (hw : b = 2^w) (m x : ℕ) :
    zipper b (m+1) x = x%b + x/b%b + b*b*zipper b m (x/(b*b)) := by
  have he : x / b / (b*b) = x / (b*b) / b := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm b (b*b)]
  unfold zipper
  dsimp only
  rw [mask_rec hb, mask_split hb hw, mask_split hb hw (x/b), he]
  ring

lemma zipper_block {b w : ℕ} (hb : 1 < b) (hw : b = 2^w) (k m a z : ℕ)
    (ha : a < (b*b)^k) :
    zipper b (k+m) (a+(b*b)^k*z) =
      zipper b k a + (b*b)^k * zipper b m z := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at ha
    have e : a = 0 := by omega
    simp [e, zipper]
  | succ k ih =>
    have hb0 : 0 < b := by omega
    have hbb : 0 < b*b := Nat.mul_pos hb0 hb0
    have hlt : a/(b*b) < (b*b)^k := (Nat.div_lt_iff_lt_mul hbb).mpr
      (by rw [← pow_succ]; exact ha)
    have e₁ (t : ℕ) : (a + b*b*t)%b = a%b := by rw [mul_assoc, Nat.add_mul_mod_self_left]
    have e₂ (t : ℕ) : (a + b*b*t)/b%b = a/b%b := by
      rw [mul_assoc, Nat.add_mul_div_left _ _ hb0, Nat.add_mul_mod_self_left]
    rw [Nat.succ_add, zipper_next hb hw, zipper_next hb hw k a,
        pow_succ' (b*b) k, mul_assoc (b*b) ((b*b)^k) z, e₁, e₂,
        Nat.add_mul_div_left _ _ hbb, ih _ hlt]
    ring

lemma zipper_lanes {b w : ℕ} (hb : 1 < b) (hw : b = 2^w)
    (k n : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < (b*b)^k) :
    zipper b (k*n) (lanes ((b*b)^k) n f) =
      lanes ((b*b)^k) n (fun j => zipper b k (f j)) := by
  induction n generalizing f with
  | zero => simp [lanes, zipper]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (k*n) k, lanes_head, lanes_head,
      zipper_block hb hw k _ _ _ (hf _ (by omega))]
    rw [ih (fun j => f (j+1)) (fun j hj => hf (j+1) (by omega))]

lemma fold_step (b d n x : ℕ) :
    foldPairs (d+1) b (((b*b)^(2^d))^n-1) x =
    foldPairs d (b*b) (((b*b)^(2^d))^n-1) (zipper b (2^d*n) x) := by
  unfold zipper
  rw [pow_mul]
  rfl

theorem fold_spec {b w : ℕ} (hb : 1 < b) (hw : b = 2^w) (d n : ℕ)
    (f : ℕ → ℕ) (hf : ∀ j < n, f j < b^(2^d)) :
    foldPairs d b ((b^(2^d))^n-1) (lanes (b^(2^d)) n f) =
    lanes (b^(2^d)) n (fun j => digitSum b (f j)) := by
  induction d generalizing b w f with
  | zero =>
    simp only [pow_zero, pow_one] at hf ⊢
    change lanes b n f = _
    apply lanes_congr
    intro j hj
    rcases Nat.eq_zero_or_pos (f j) with he | he
    · simp [he, digitSum]
    simp [digitSum, Nat.digits_of_lt b (f j) he.ne' (hf j hj)]
  | succ d ih =>
    have hpow : b^(2^(d+1)) = (b*b)^(2^d) := by
      rw [pow_succ' 2 d, pow_mul, pow_two]
    rw [hpow] at hf ⊢
    have hstep (j : ℕ) (hj : j < n) :
        zipper b (2^d) (f j) < (b*b)^(2^d) ∧
        digitSum (b*b) (zipper b (2^d) (f j)) = digitSum b (f j) :=
      pair_digits hb hw (f j) (2^d) (hf j hj)
    have h2 : 1 < b*b := by nlinarith
    have hw2 : b*b = 2^(w+w) := by rw [pow_add, hw]
    rw [fold_step, zipper_lanes hb hw _ _ _ hf, ih h2 hw2 _ (fun j hj => (hstep j hj).1)]
    exact lanes_congr fun j hj => (hstep j hj).2

end HarshadSweep
