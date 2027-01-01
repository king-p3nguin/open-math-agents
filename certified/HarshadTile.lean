import HarshadFold
namespace HarshadSweep

open Finset OMA.S_harshad_quotient_sequences_from_one_terminate
open OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H1_R2

lemma digit_upper {k x : ℕ} (h : x < 16^k) : digitSum 16 x ≤ 15*k := by
  induction k generalizing x with
  | zero =>
    have he : x = 0 := by simpa using h
    simp [he, digitSum]
  | succ k ih =>
    have hlt : x/16 < 16^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr
      (by rw [← pow_succ]; exact h)
    rw [digit_rec (by decide : 1 < 16)]
    have := ih hlt
    omega

lemma slot_shift {w l j t : ℕ} (ht : t < 2^w) (hne : l ≠ j) :
    slot (2^w) j (t <<< (w*l)) = 0 := by
  unfold slot
  rw [Nat.shiftLeft_eq, pow_mul]
  have hb : 0 < (2:ℕ)^w := by positivity
  rcases lt_or_gt_of_ne hne with hl | hl
  · have hlt : t*(2^w)^l < (2^w)^j := by
      calc t*(2^w)^l < 2^w*(2^w)^l :=
              Nat.mul_lt_mul_of_pos_right ht (by positivity)
           _ = (2^w)^(l+1) := (pow_succ' _ _).symm
           _ ≤ _ := Nat.pow_le_pow_right hb hl
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
  · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ l from hl)
    have he : t*(2^w)^l = (2^w)^j * (2^w*(t*(2^w)^s)) := by
      rw [hs, pow_add, pow_succ]
      ring
    rw [he, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_mod_right]

lemma slot_absent {w : ℕ} (hw : 65536 < 2^w) (i j : ℕ)
    (edges : List (ℕ × ℕ)) (hn : ∀ p ∈ edges, p.1 ≠ 128*i+j) :
    slot (2^w) j (flagged w i edges) = 0 := by
  unfold flagged
  induction edges with
  | nil => simp [slot]
  | cons p es ih =>
    have hnext := ih (fun q h => hn q (List.mem_cons_of_mem _ h))
    have hp := hn p List.mem_cons_self
    rw [List.foldr_cons]
    split
    next h =>
      have eq : p.1 / 128 = i := eq_of_beq h
      have ne : p.1 % 128 ≠ j := by omega
      rw [slot_or, slot_shift hw ne, hnext]
      rfl
    next => exact hnext

lemma slot_copies {w x j : ℕ} (hx : x < 2^w) (hj : j < 128) :
    slot (2^w) j (copies w 7 x) = x := by
  rw [copies_spec]
  exact slot_lanes (by positivity) (fun _ => x) (fun _ _ => hx) j hj

/-- A zero xor cannot produce a carry. The bounds keep carries out of neighboring lanes. -/
lemma slot_hit {w j : ℕ} (hw : 131071 < 2^w) (hj : j < 128)
    (f g : ℕ → ℕ) (hf : ∀ i < 128, f i < 65536) (hg : ∀ i < 128, g i < 65536)
    (he : f j = g j) :
    slot (2^w) j ((((lanes (2^w) 128 f ^^^ lanes (2^w) 128 g) + copies w 7 65535)
      &&& copies w 7 65536)) = 0 := by
  have hf' (i) (hi : i < 128) : f i < 2^w := by have := hf i hi; omega
  have hg' (i) (hi : i < 128) : g i < 2^w := by have := hg i hi; omega
  have hu (i) (hi : i < 128) : (f i ^^^ g i) + 65535 < 2^w := by
    have hz : (f i ^^^ g i) < 2^16 := Nat.xor_lt_two_pow (hf i hi) (hg i hi)
    omega
  have cp : copies w 7 65535 = lanes (2^w) 128 (fun _ => 65535) := copies_spec w 7 65535
  rw [slot_and, lanes_xor rfl _ _ _ hf' hg', cp, lanes_add, slot_lanes (by positivity) _ hu j hj,
      slot_copies (show 65536 < 2^w by omega) hj, he, Nat.xor_self]
  decide

theorem tile_sound (x d i j : ℕ) (edges : List (ℕ × ℕ))
    (hd : 7 ≤ d) (hd' : d ≤ 12)
    (hx : x < 16^(2^d-6)) (hi : 128*(i+1) ≤ 2^d) (hj : j < 128)
    (hs : digitSum 16 (x * factor (128*i+j)) = factor (128*i+j))
    (hc : tile x d i edges = true) : ∃ p ∈ edges, p.1 = 128*i+j := by
  let w := 4*2^d
  have hw : 2^w = 16^(2^d) := by unfold w; rw [pow_mul]; rfl
  have lo : 128 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have up : 2^d ≤ 4096 := Nat.pow_le_pow_right (by decide : 0 < 2) hd'
  have hw0 : 131071 < 2^w := lt_of_lt_of_le (by decide : 131071 < 2^17)
    (Nat.pow_le_pow_right (by decide) (by unfold w; omega))
  let f := fun r => x * factor (128*i+r)
  let g := fun r => factor (128*i+r)
  have hg (r) (hr : r < 128) : g r < 65536 := by unfold g factor; omega
  have hf (r) (hr : r < 128) : f r < 16^(2^d) := by
    have hk : g r < 16^6 := lt_trans (hg r hr) (by decide)
    calc
      f r = x * g r := rfl
      _ ≤ 16^(2^d-6) * g r := Nat.mul_le_mul_right _ hx.le
      _ < 16^(2^d-6) * 16^6 := Nat.mul_lt_mul_of_pos_left hk (by positivity)
      _ = 16^(2^d) := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hz (r) (hr : r < 128) : digitSum 16 (f r) < 65536 := by
    have := digit_upper (hf r hr)
    omega
  have fold : foldPairs d 16 ((1 <<< (w*128))-1) (products w i x) =
      lanes (2^w) 128 (fun r => digitSum 16 (f r)) := by
    rw [products_spec, Nat.shiftLeft_eq, one_mul, pow_mul, hw]
    exact fold_spec (by decide : 1 < 16) (by decide : 16 = 2^4) d 128 f hf
  have one : products w i 1 = lanes (2^w) 128 g := by
    rw [products_spec]
    apply lanes_congr
    intro r _
    exact one_mul _
  have eq := eq_of_beq hc
  change (((foldPairs d 16 ((1 <<< (w*128))-1) (products w i x) ^^^ products w i 1) +
    copies w 7 65535) &&& copies w 7 65536) ||| flagged w i edges = copies w 7 65536 at eq
  by_contra! bad
  have hbit := congrArg (slot (2^w) j) eq
  have lt : 65536 < 2^w := by omega
  rw [fold, one, slot_or, slot_absent lt i j edges bad,
    slot_hit hw0 hj (fun r => digitSum 16 (f r)) g hz hg hs,
    slot_copies lt hj] at hbit
  contradiction

end HarshadSweep
