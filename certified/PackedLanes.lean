import OMAReductions.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H1_R2
import HarshadRoute

-- Credit: @king-p3nguin
-- Credit: @Cube-Oakley for the parent reduction, its mask and digit-sum lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f44d1c5bebd7c4b9658cf61f8d2b693066473796/reductions/harshad-quotient-sequences-from-one-terminate.R1.H3.R1.H1.R2.lean (via LTS Wiki)

namespace HarshadSweep

open Finset OMA.S_harshad_quotient_sequences_from_one_terminate
open OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H1_R2

/-- Pack low lane first. The encoding is linear even before a bound is imposed. -/
def lanes (b n : ℕ) (f : ℕ → ℕ) := ∑ j ∈ range n, b^j * f j

lemma lanes_head (b n : ℕ) (f : ℕ → ℕ) :
    lanes b (n+1) f = f 0 + b * lanes b n (fun j => f (j+1)) := by
  unfold lanes
  rw [sum_range_succ', mul_sum]
  simp only [pow_zero, one_mul, pow_succ', mul_assoc, add_comm]

lemma lanes_congr {b n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    lanes b n f = lanes b n g := by
  exact sum_congr rfl fun i hi => congrArg (b^i * ·) (h i (mem_range.mp hi))

lemma lanes_join (b n m : ℕ) (f : ℕ → ℕ) :
    lanes b (n+m) f = lanes b n f + b^n * lanes b m (fun j => f (n+j)) := by
  unfold lanes
  rw [sum_range_add, mul_sum]
  simp only [pow_add, mul_assoc]

lemma lanes_add (b n : ℕ) (f g : ℕ → ℕ) :
    lanes b n f + lanes b n g = lanes b n (fun j => f j + g j) := by
  simp only [lanes, mul_add, sum_add_distrib]

lemma lanes_double (b n : ℕ) (f : ℕ → ℕ) :
    lanes b n f * 2 = lanes b n (fun j => f j * 2) := by
  simp only [lanes, sum_mul, mul_assoc]

lemma copies_spec (w n x : ℕ) :
    copies w n x = lanes (2^w) (2^n) (fun _ => x) := by
  induction n with
  | zero => simp [copies, lanes]
  | succ n ih =>
    change copies w n x + (copies w n x <<< (w*2^n)) = _
    rw [ih, Nat.shiftLeft_eq, pow_succ 2 n, mul_two, lanes_join, pow_mul, mul_comm _ ((2^w)^(2^n))]

lemma series_spec (w n a t : ℕ) :
    series w n a t = (lanes (2^w) (2^n) (fun j => a+t*j),
      lanes (2^w) (2^n) (fun _ => t*2^n)) := by
  induction n with
  | zero => simp [series, lanes]
  | succ n ih =>
    let z := series w n a t
    change (z.1 + ((z.1 + z.2) <<< (w*2^n)), (z.2 + (z.2 <<< (w*2^n)))*2) = _
    dsimp only [z]
    rw [ih]
    simp only [Nat.shiftLeft_eq, pow_mul, pow_succ 2 n, mul_two (2^n)]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · rw [lanes_join, lanes_add, mul_comm _ ((2^w)^(2^n))]
      congr 2
      apply lanes_congr
      intro i _
      ring
    · rw [lanes_join, mul_comm _ ((2^w)^(2^n)), ← lanes_join (2^w) (2^n) (2^n) (fun _ => t*2^n),
        lanes_double]
      rw [← lanes_join (2^w) (2^n) (2^n) (fun _ => t*(2^n+2^n))]
      apply lanes_congr
      intro i _
      ring

lemma products_spec (w i x : ℕ) :
    products w i x = lanes (2^w) 128 (fun j => x * factor (128*i+j)) := by
  unfold products
  rw [series_spec]
  change lanes (2^w) 128 (fun j => x*factor (128*i)+15*x*j) = _
  apply lanes_congr
  intro j _
  unfold factor
  ring

def slot (b i n : ℕ) := n / b^i % b

lemma slot_lanes {b n : ℕ} (hb : 0 < b) (f : ℕ → ℕ)
    (hf : ∀ j < n, f j < b) (j : ℕ) (hj : j < n) :
    slot b j (lanes b n f) = f j := by
  unfold slot
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    rw [lanes_head]
    have h0 := hf 0 (by omega)
    cases j with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb,
        Nat.div_eq_of_lt h0, zero_add]
      exact ih _ (fun t ht => hf (t+1) (by omega)) j (by omega)

lemma lanes_xor {b w : ℕ} (hw : b = 2^w) (n : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ j < n, f j < b) (hg : ∀ j < n, g j < b) :
    (lanes b n f ^^^ lanes b n g) = lanes b n (fun j => f j ^^^ g j) := by
  subst b
  induction n generalizing f g with
  | zero => simp [lanes]
  | succ n ih =>
    rw [lanes_head, lanes_head _ _ g, lanes_head]
    have f0 := hf 0 (by omega)
    have g0 := hg 0 (by omega)
    have hpos : 0 < 2^w := by positivity
    conv_lhs => rw [← Nat.mod_add_div (_ ^^^ _) (2^w)]
    rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos,
      Nat.mod_eq_of_lt f0, Nat.mod_eq_of_lt g0, Nat.div_eq_of_lt f0, Nat.div_eq_of_lt g0,
      zero_add, zero_add]
    rw [ih _ _ (fun i h => hf (i+1) (by omega)) (fun i h => hg (i+1) (by omega))]

lemma slot_and (w j a b : ℕ) :
    slot (2^w) j (a &&& b) = (slot (2^w) j a &&& slot (2^w) j b) := by
  unfold slot
  rw [← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

lemma slot_or (w j a b : ℕ) :
    slot (2^w) j (a ||| b) = (slot (2^w) j a ||| slot (2^w) j b) := by
  unfold slot
  rw [← pow_mul, Nat.or_div_two_pow, Nat.or_mod_two_pow]

end HarshadSweep
