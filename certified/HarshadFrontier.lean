import HarshadTile
namespace HarshadSweep

open Finset OMA.S_harshad_quotient_sequences_from_one_terminate
open OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H1_R2

/-- The frontier operator in H1, written with numerical base and modulus. -/
def next16 (S : Finset ℕ) : Finset ℕ :=
  S.biUnion fun x =>
    let L := Nat.log 16 x + 1
    let U := L + Nat.log 16 L + 3
    ((range (15 * U + 1)).filter fun k =>
      (1 < k ∧ k % 5 = 1) ∧ x * k % 15 = k % 15 ∧
      digitSum 16 (x * k) = k).image fun k => (x * k).divMaxPow 16

lemma out_eq {x : ℕ} {p : ℕ × ℕ} (h : proper x p = true) :
    out x p = (x * factor p.1).divMaxPow 16 := by
  let y := out x p
  change (x * factor p.1 == y <<< (4*p.2) && y % 16 != 0) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  have hy : ¬ 16 ∣ y := fun hd => h.2 (Nat.mod_eq_zero_of_dvd hd)
  have eq : x * factor p.1 = 16^p.2 * y := by
    rw [h.1, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm y]
    rfl
  have he := Nat.pow_padicValNat_mul_divMaxPow 16 y
  rw [padicValNat.eq_zero_of_not_dvd hy, pow_zero, one_mul] at he
  rw [eq, Nat.divMaxPow_base_pow_mul (by decide), he]

lemma included {v : Row} (hv : checked v = true) (k : ℕ)
    (hk : k < 15 * (Nat.log 16 v.x + 1 + Nat.log 16 (Nat.log 16 v.x + 1) + 3) + 1)
    (hc : k%5 = 1) (hr : v.x*k%15 = k%15) (hs : digitSum 16 (v.x*k) = k) :
    (v.x*k).divMaxPow 16 ∈ v.edges.map (out v.x) := by
  simp only [checked, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hv
  obtain ⟨⟨⟨⟨⟨hres,hd,hd'⟩,hl,hu⟩,hx⟩,hp⟩,ht⟩ := hv
  have hx0 : v.x ≠ 0 := by omega
  rw [Nat.shiftLeft_eq, one_mul, pow_mul] at hx
  change v.x < 16^(v.groups*128-6) at hx
  have hlx := Nat.log_lt_of_lt_pow hx0 hx
  have hup : 2^v.d ≤ 4096 := Nat.pow_le_pow_right (by decide : 0 < 2) hd'
  have hll : Nat.log 16 (Nat.log 16 v.x+1) < 3 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    omega
  let i := k/15/128
  let j := k/15%128
  have hi : i < v.groups := by unfold i; omega
  have hj : j < 128 := Nat.mod_lt _ (by decide)
  have he : factor (128*i+j) = k := by
    unfold factor i j
    rw [Nat.mul_mod] at hr
    rcases hres with h | h <;> rw [h] at hr <;> omega
  have hf : v.x < 16^(2^v.d-6) :=
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨p,mem,eg⟩ := tile_sound v.x v.d i j v.edges hd hd' hf (by omega) hj
    (by rw [he]; exact hs) (ht i hi)
  exact List.mem_map.mpr ⟨p,mem, by rw [out_eq (hp p mem), eg, he]⟩

lemma one_level (xs : List Row) (ok : verify xs = true)
    (S : Finset ℕ) (subset : ∀ x ∈ S, x ∈ input xs) :
    ∀ y ∈ next16 S, y ∈ output xs := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := mem_biUnion.mp hy
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
  obtain ⟨hm, ⟨_,hc⟩, hr, hs⟩ := mem_filter.mp hk
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (subset x hx)
  have hit := included (List.all_eq_true.mp ok v hv) k (mem_range.mp hm) hc hr hs
  exact List.mem_flatMap.mpr ⟨v,hv,hit⟩

lemma Route.covers {a b : List ℕ} {t : ℕ} (r : Route a t b)
    (S : Finset ℕ) (ha : ∀ x ∈ S, x ∈ a) :
    ∀ y ∈ next16^[t] S, y ∈ b := by
  induction r generalizing S with
  | step rows h => exact one_level rows h S ha
  | @join a b c d i j _ _ he ih₁ ih₂ =>
    rw [Nat.add_comm i j, Function.iterate_add_apply]
    apply ih₂
    rw [← eq_of_beq he]
    exact ih₁ S ha

theorem first_level : ∀ x ∈ next16 {1}, x ∈ ([6,11] : List ℕ) := by
  have test : ∀ k ∈ List.range 61, 1 < k → k%5 = 1 → digitSum 16 k = k →
      k.divMaxPow 16 ∈ ([6,11] : List ℕ) := by decide +kernel
  intro y hy
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
  rw [mem_singleton.mp hx] at hy
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
  obtain ⟨hm,⟨h1,h5⟩,_,hs⟩ := mem_filter.mp hk
  rw [one_mul] at hs ⊢
  have hu : 15 * (Nat.log 16 1 + 1 + Nat.log 16 (Nat.log 16 1 + 1) + 3) + 1 = 61 := by decide
  exact test k (List.mem_range.mpr (hu ▸ mem_range.mp hm)) h1 h5 hs

lemma card_bound {n : ℕ} {b : List ℕ} (hr : Route [6,11] n b) (hb : b.length ≤ 1) :
    (next16^[n] (next16 {1})).card ≤ 1 := by
  have sub : next16^[n] (next16 {1}) ⊆ b.toFinset := by
    intro x h
    exact List.mem_toFinset.mpr (hr.covers (next16 {1}) first_level x h)
  exact (card_le_card sub).trans ((List.toFinset_card_le b).trans hb)

/-- The only information needed from the numerical certificates. -/
theorem certified_H1 (proof : ∃ b : List ℕ, Route [6,11] 925 b ∧ b.length ≤ 1) : H1 := by
  obtain ⟨b, hr, hb⟩ := proof
  change (next16^[925+1] {1}).card ≤ 1
  rw [Function.iterate_succ_apply]
  exact card_bound hr hb

end HarshadSweep
