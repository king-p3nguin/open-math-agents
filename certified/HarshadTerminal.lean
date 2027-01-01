import HarshadFrontier

-- Credit: @king-p3nguin
-- Credit: @Cube-Oakley for prefix_mem, strip_mul, unique_depth and last_branch16.
-- Credit: @PythonProgrammer77 for the path in last_branch16.

namespace HarshadSweep

open Finset OMA.S_harshad_quotient_sequences_from_one_terminate
open OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H1_R2

def branch (n : ℕ) (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧
  (∀ i < n, 2 ≤ digitSum 16 (a (i+1)) ∧ a (i+1) = a i * digitSum 16 (a (i+1))) ∧
  ∀ i < n, digitSum 16 (a (i+1)) % 5 = 1

theorem terminal_mem {n : ℕ} {a : ℕ → ℕ} (ha : branch n a) :
    (a n).divMaxPow 16 ∈ next16^[n] {1} :=
  prefix_mem (by decide : 7 ≤ 16) (a := a) (N := n) ha.2.1 ha.1
    (fun k => 1 < k ∧ k % 5 = 1) n le_rfl
    (fun i hi => ⟨(ha.2.1 i hi).1, ha.2.2 i hi⟩)

lemma unique_prefix {n : ℕ} (b : (next16^[n] {1}).card ≤ 1)
    {a c : ℕ → ℕ} (ha : branch n a) (hc : branch n c) : ∀ i ≤ n, c i = a i := by
  have e := card_le_one_iff.mp b (terminal_mem hc) (terminal_mem ha)
  exact (unique_depth (by decide : 1 < 16) hc.2.1 hc.1 ha.2.1 ha.1
    (le_refl n) (le_refl n) e).2

lemma profile {n : ℕ} (b : (next16^[n] {1}).card ≤ 1)
    {a : ℕ → ℕ} (path : branch n a)
    (stop : ∀ k : ℕ, 2 ≤ k → k % 5 = 1 → digitSum 16 (a n * k) ≠ k) :
    (next16^[n] {1}).card = 1 ∧ next16^[n+1] {1} = ∅ := by
  have ha := terminal_mem path
  refine ⟨Nat.le_antisymm b (card_pos.mpr ⟨_,ha⟩), ?_⟩
  rw [Function.iterate_succ_apply']
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
  obtain ⟨k,hk,_⟩ := mem_image.mp hy
  obtain ⟨_,⟨hlt,hmod⟩,_,hd⟩ := mem_filter.mp hk
  have he := card_le_one_iff.mp b hx ha
  apply stop k hlt hmod
  rw [he] at hd
  exact (strip_mul (by decide : 1 < 16) (a n) k).1.symm.trans hd

/-- Even before normalization there is exactly one prefix at this length. -/
theorem forced_prefix (h : H1) :
    ∃ a : ℕ → ℕ, branch 926 a ∧ ∀ c, branch 926 c → ∀ i ≤ 926, c i = a i := by
  obtain ⟨a,h0,hs,hm,_,_⟩ := last_branch16
  have ha : branch 926 a := ⟨h0,hs,hm⟩
  exact ⟨a,ha,fun _ hc => unique_prefix h ha hc⟩

theorem terminal_profile (h : H1) :
    (next16^[926] {1}).card = 1 ∧ next16^[927] {1} = ∅ := by
  obtain ⟨a,h0,hs,hm,stop,_⟩ := last_branch16
  exact profile (n := 926) (a := a) h ⟨h0,hs,hm⟩ stop

lemma singletonOfRoute {n x : ℕ} (hr : Route [6,11] n [x])
    (hp : (next16^[n+1] {1}).card = 1) :
    next16^[n+1] {1} = {x} := by
  apply eq_of_subset_of_card_le
  · rw [Function.iterate_succ_apply]
    intro y hy
    exact mem_singleton.mpr (List.mem_singleton.mp (hr.covers _ first_level y hy))
  · rw [hp,card_singleton]

end HarshadSweep
