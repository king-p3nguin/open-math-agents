import OMAReductions.R_oeis_a353008_R1
import Mathlib

namespace OEIS_A353008

def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then modPow f (a * a % m) (e / 2) m
    else a * modPow f (a * a % m) (e / 2) m % m

theorem modPow_eq (f a e m : ℕ) : modPow f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [modPow]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega

def checkLucas (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  (L.map (fun qk => qk.1 ^ qk.2)).prod == p - 1 && modPow 80 a (p - 1) p == 1 &&
    L.all (fun qk => modPow 80 a ((p - 1) / qk.1) p != 1)

theorem primeFromLucas (p a : ℕ) (L : List (ℕ × ℕ)) (hc : checkLucas p a L = true) (hp : 1 < p)
    (hL : ∀ qk ∈ L, qk.1.Prime) : p.Prime := by
  simp only [checkLucas, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq,
    modPow_eq] at hc
  obtain ⟨⟨hprod, hpow⟩, hall⟩ := hc
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp
  apply lucas_primality p (a : ZMod p)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow, Nat.cast_one]
  · intro q hq hdvd heq
    rw [← hprod] at hdvd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨qk, hqk, rfl⟩ := List.mem_map.mp hr
    have hq' : q = qk.1 := (Nat.prime_dvd_prime_iff_eq hq (hL qk hqk)).mp (hq.dvd_of_dvd_pow hqr)
    subst hq'
    apply hall qk hqk
    have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / qk.1)) 1 p).mp
      (by rw [Nat.cast_pow, Nat.cast_one]; exact heq)
    rw [h1] at h2
    exact h2

def factorVal : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * factorVal rest

def divCount : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_, e) :: rest => (e + 1) * divCount rest

def strictSorted : List (ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | (p, _) :: (q, f) :: rest => p < q && strictSorted ((q, f) :: rest)

theorem strictSorted_cons {p e : ℕ} {rest : List (ℕ × ℕ)}
    (h : strictSorted ((p, e) :: rest) = true) :
    (∀ qf ∈ rest, p < qf.1) ∧ strictSorted rest = true := by
  induction rest generalizing p e with
  | nil => simp [strictSorted]
  | cons qf tail ih =>
    simp only [strictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hpq, hrest⟩ := h
    obtain ⟨htail, _⟩ := ih hrest
    refine ⟨?_, hrest⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hpq
    · exact Nat.lt_trans hpq (htail x hx)

theorem not_dvd_factorVal (p : ℕ) (hp : p.Prime) (L : List (ℕ × ℕ))
    (hL : ∀ qf ∈ L, qf.1.Prime) (hlt : ∀ qf ∈ L, p < qf.1) :
    ¬ (p ∣ factorVal L) := by
  induction L with
  | nil =>
    simp [factorVal]
    exact hp.ne_one
  | cons qf rest ih =>
    simp only [factorVal]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with hd1 | hd2
    · have hq : qf.1.Prime := hL qf (List.mem_cons_self ..)
      have hpq : p = qf.1 := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd1)
      have hlt' : p < qf.1 := hlt qf (List.mem_cons_self ..)
      omega
    · exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
        (fun x hx => hlt x (List.mem_cons_of_mem _ hx)) hd2

theorem card_divisors_factorVal (L : List (ℕ × ℕ))
    (hs : strictSorted L = true) (hp : ∀ qf ∈ L, qf.1.Prime) :
    (factorVal L).divisors.card = divCount L := by
  induction L with
  | nil => simp [factorVal, divCount]
  | cons pe rest ih =>
    obtain ⟨p, e⟩ := pe
    have hpe : p.Prime := hp (p, e) (List.mem_cons_self ..)
    have hrest_p : ∀ qf ∈ rest, qf.1.Prime := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    obtain ⟨hlt, hrest_s⟩ := strictSorted_cons hs
    have hndvd : ¬ (p ∣ factorVal rest) := not_dvd_factorVal p hpe rest hrest_p hlt
    have hcop : (p ^ e).Coprime (factorVal rest) := (hpe.coprime_iff_not_dvd.mpr hndvd).pow_left e
    simp only [factorVal, divCount]
    rw [hcop.card_divisors_mul, ih hrest_s hrest_p]
    rw [Nat.divisors_prime_pow hpe, Finset.card_map, Finset.card_range]

theorem witness_from_factors (n k : ℕ) (L : List (ℕ × ℕ))
    (hk : 0 < k) (hval : k ^ 2 + 1 = factorVal L) (hdiv : divCount L = 2 * n)
    (hs : strictSorted L = true) (hp : ∀ qf ∈ L, qf.1.Prime) :
    OMA.S_oeis_a353008.IsWitness n k := by
  refine ⟨hk, ?_⟩
  rw [hval, card_divisors_factorVal L hs hp, hdiv]

private theorem p_2_prime : Nat.Prime 2 := by decide
private theorem p_3_prime : Nat.Prime 3 := by decide
private theorem p_5_prime : Nat.Prime 5 := by decide
private theorem p_7_prime : Nat.Prime 7 := by decide

private theorem p_11_prime : Nat.Prime 11 :=
  primeFromLucas 11 2 [(2, 1), (5, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
  )

private theorem p_13_prime : Nat.Prime 13 :=
  primeFromLucas 13 2 [(2, 2), (3, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
  )

private theorem p_17_prime : Nat.Prime 17 :=
  primeFromLucas 17 3 [(2, 4)] (by decide +kernel) (by decide) (fun qk hx => by rw [List.mem_singleton] at hx; subst hx; exact p_2_prime)

private theorem p_19_prime : Nat.Prime 19 :=
  primeFromLucas 19 2 [(2, 1), (3, 2)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
  )

private theorem p_23_prime : Nat.Prime 23 :=
  primeFromLucas 23 5 [(2, 1), (11, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_11_prime
  )

private theorem p_29_prime : Nat.Prime 29 :=
  primeFromLucas 29 2 [(2, 2), (7, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_7_prime
  )

private theorem p_37_prime : Nat.Prime 37 :=
  primeFromLucas 37 2 [(2, 2), (3, 2)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
  )

private theorem p_41_prime : Nat.Prime 41 :=
  primeFromLucas 41 6 [(2, 3), (5, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
  )

private theorem p_43_prime : Nat.Prime 43 :=
  primeFromLucas 43 3 [(2, 1), (3, 1), (7, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_7_prime
  )

private theorem p_47_prime : Nat.Prime 47 :=
  primeFromLucas 47 5 [(2, 1), (23, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_23_prime
  )

private theorem p_53_prime : Nat.Prime 53 :=
  primeFromLucas 53 2 [(2, 2), (13, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_13_prime
  )

private theorem p_59_prime : Nat.Prime 59 :=
  primeFromLucas 59 2 [(2, 1), (29, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_29_prime
  )

private theorem p_61_prime : Nat.Prime 61 :=
  primeFromLucas 61 2 [(2, 2), (3, 1), (5, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_5_prime
  )

private theorem p_73_prime : Nat.Prime 73 :=
  primeFromLucas 73 5 [(2, 3), (3, 2)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
  )

private theorem p_79_prime : Nat.Prime 79 :=
  primeFromLucas 79 3 [(2, 1), (3, 1), (13, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_13_prime
  )

private theorem p_89_prime : Nat.Prime 89 :=
  primeFromLucas 89 3 [(2, 3), (11, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_11_prime
  )

private theorem p_97_prime : Nat.Prime 97 :=
  primeFromLucas 97 5 [(2, 5), (3, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
  )

private theorem p_107_prime : Nat.Prime 107 :=
  primeFromLucas 107 2 [(2, 1), (53, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_53_prime
  )

private theorem p_109_prime : Nat.Prime 109 :=
  primeFromLucas 109 6 [(2, 2), (3, 3)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
  )

private theorem p_113_prime : Nat.Prime 113 :=
  primeFromLucas 113 3 [(2, 4), (7, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_7_prime
  )

private theorem p_127_prime : Nat.Prime 127 :=
  primeFromLucas 127 3 [(2, 1), (3, 2), (7, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_7_prime
  )

private theorem p_137_prime : Nat.Prime 137 :=
  primeFromLucas 137 3 [(2, 3), (17, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_17_prime
  )

private theorem p_157_prime : Nat.Prime 157 :=
  primeFromLucas 157 5 [(2, 2), (3, 1), (13, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_13_prime
  )

private theorem p_179_prime : Nat.Prime 179 :=
  primeFromLucas 179 2 [(2, 1), (89, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_89_prime
  )

private theorem p_211_prime : Nat.Prime 211 :=
  primeFromLucas 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_5_prime
    · exact p_7_prime
  )

private theorem p_227_prime : Nat.Prime 227 :=
  primeFromLucas 227 2 [(2, 1), (113, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_113_prime
  )

private theorem p_241_prime : Nat.Prime 241 :=
  primeFromLucas 241 7 [(2, 4), (3, 1), (5, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_5_prime
  )

private theorem p_257_prime : Nat.Prime 257 :=
  primeFromLucas 257 3 [(2, 8)] (by decide +kernel) (by decide) (fun qk hx => by rw [List.mem_singleton] at hx; subst hx; exact p_2_prime)

private theorem p_271_prime : Nat.Prime 271 :=
  primeFromLucas 271 6 [(2, 1), (3, 3), (5, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_5_prime
  )

private theorem p_293_prime : Nat.Prime 293 :=
  primeFromLucas 293 2 [(2, 2), (73, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_73_prime
  )

private theorem p_367_prime : Nat.Prime 367 :=
  primeFromLucas 367 6 [(2, 1), (3, 1), (61, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_61_prime
  )

private theorem p_587_prime : Nat.Prime 587 :=
  primeFromLucas 587 2 [(2, 1), (293, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_293_prime
  )

private theorem p_673_prime : Nat.Prime 673 :=
  primeFromLucas 673 5 [(2, 5), (3, 1), (7, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_7_prime
  )

private theorem p_709_prime : Nat.Prime 709 :=
  primeFromLucas 709 2 [(2, 2), (3, 1), (59, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_59_prime
  )

private theorem p_827_prime : Nat.Prime 827 :=
  primeFromLucas 827 2 [(2, 1), (7, 1), (59, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_7_prime
    · exact p_59_prime
  )

private theorem p_1697_prime : Nat.Prime 1697 :=
  primeFromLucas 1697 3 [(2, 5), (53, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_53_prime
  )

private theorem p_2213_prime : Nat.Prime 2213 :=
  primeFromLucas 2213 2 [(2, 2), (7, 1), (79, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_7_prime
    · exact p_79_prime
  )

private theorem p_3253_prime : Nat.Prime 3253 :=
  primeFromLucas 3253 2 [(2, 2), (3, 1), (271, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_271_prime
  )

private theorem p_4513_prime : Nat.Prime 4513 :=
  primeFromLucas 4513 7 [(2, 5), (3, 1), (47, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_47_prime
  )

private theorem p_4583_prime : Nat.Prime 4583 :=
  primeFromLucas 4583 5 [(2, 1), (29, 1), (79, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_29_prime
    · exact p_79_prime
  )

private theorem p_5501_prime : Nat.Prime 5501 :=
  primeFromLucas 5501 2 [(2, 2), (5, 3), (11, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_11_prime
  )

private theorem p_5521_prime : Nat.Prime 5521 :=
  primeFromLucas 5521 11 [(2, 4), (3, 1), (5, 1), (23, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_5_prime
    · exact p_23_prime
  )

private theorem p_6781_prime : Nat.Prime 6781 :=
  primeFromLucas 6781 2 [(2, 2), (3, 1), (5, 1), (113, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_5_prime
    · exact p_113_prime
  )

private theorem p_8219_prime : Nat.Prime 8219 :=
  primeFromLucas 8219 2 [(2, 1), (7, 1), (587, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_7_prime
    · exact p_587_prime
  )

private theorem p_11317_prime : Nat.Prime 11317 :=
  primeFromLucas 11317 2 [(2, 2), (3, 1), (23, 1), (41, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_23_prime
    · exact p_41_prime
  )

private theorem p_12841_prime : Nat.Prime 12841 :=
  primeFromLucas 12841 21 [(2, 3), (3, 1), (5, 1), (107, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_5_prime
    · exact p_107_prime
  )

private theorem p_14939_prime : Nat.Prime 14939 :=
  primeFromLucas 14939 2 [(2, 1), (7, 1), (11, 1), (97, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_7_prime
    · exact p_11_prime
    · exact p_97_prime
  )

private theorem p_34499_prime : Nat.Prime 34499 :=
  primeFromLucas 34499 2 [(2, 1), (47, 1), (367, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_47_prime
    · exact p_367_prime
  )

private theorem p_36389_prime : Nat.Prime 36389 :=
  primeFromLucas 36389 3 [(2, 2), (11, 1), (827, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_11_prime
    · exact p_827_prime
  )

private theorem p_43517_prime : Nat.Prime 43517 :=
  primeFromLucas 43517 2 [(2, 2), (11, 1), (23, 1), (43, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_11_prime
    · exact p_23_prime
    · exact p_43_prime
  )

private theorem p_870341_prime : Nat.Prime 870341 :=
  primeFromLucas 870341 2 [(2, 2), (5, 1), (43517, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_43517_prime
  )

private theorem p_1161343_prime : Nat.Prime 1161343 :=
  primeFromLucas 1161343 3 [(2, 1), (3, 2), (7, 1), (13, 1), (709, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_7_prime
    · exact p_13_prime
    · exact p_709_prime
  )

private theorem p_1309207_prime : Nat.Prime 1309207 :=
  primeFromLucas 1309207 3 [(2, 1), (3, 1), (23, 1), (53, 1), (179, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_23_prime
    · exact p_53_prime
    · exact p_179_prime
  )

private theorem p_4598837_prime : Nat.Prime 4598837 :=
  primeFromLucas 4598837 2 [(2, 2), (11, 1), (19, 1), (5501, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_11_prime
    · exact p_19_prime
    · exact p_5501_prime
  )

private theorem p_25904621_prime : Nat.Prime 25904621 :=
  primeFromLucas 25904621 2 [(2, 2), (5, 1), (7, 1), (41, 1), (4513, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_7_prime
    · exact p_41_prime
    · exact p_4513_prime
  )

private theorem p_27872233_prime : Nat.Prime 27872233 :=
  primeFromLucas 27872233 5 [(2, 3), (3, 1), (1161343, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_1161343_prime
  )

private theorem p_167233399_prime : Nat.Prime 167233399 :=
  primeFromLucas 167233399 11 [(2, 1), (3, 1), (27872233, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_27872233_prime
  )

private theorem p_361644277_prime : Nat.Prime 361644277 :=
  primeFromLucas 361644277 2 [(2, 2), (3, 1), (7, 1), (43, 1), (59, 1), (1697, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_7_prime
    · exact p_43_prime
    · exact p_59_prime
    · exact p_1697_prime
  )

private theorem p_4013601577_prime : Nat.Prime 4013601577 :=
  primeFromLucas 4013601577 7 [(2, 3), (3, 1), (167233399, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_167233399_prime
  )

private theorem p_13751767793_prime : Nat.Prime 13751767793 :=
  primeFromLucas 13751767793 3 [(2, 4), (7, 1), (8219, 1), (14939, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_7_prime
    · exact p_8219_prime
    · exact p_14939_prime
  )

private theorem p_19492072997_prime : Nat.Prime 19492072997 :=
  primeFromLucas 19492072997 2 [(2, 2), (11, 1), (12841, 1), (34499, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_11_prime
    · exact p_12841_prime
    · exact p_34499_prime
  )

private theorem p_33055551181_prime : Nat.Prime 33055551181 :=
  primeFromLucas 33055551181 6 [(2, 2), (3, 2), (5, 1), (211, 1), (870341, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_5_prime
    · exact p_211_prime
    · exact p_870341_prime
  )

private theorem p_64217625233_prime : Nat.Prime 64217625233 :=
  primeFromLucas 64217625233 3 [(2, 4), (4013601577, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_4013601577_prime
  )

private theorem p_426984770981_prime : Nat.Prime 426984770981 :=
  primeFromLucas 426984770981 2 [(2, 2), (5, 1), (23, 1), (709, 1), (1309207, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_23_prime
    · exact p_709_prime
    · exact p_1309207_prime
  )

private theorem p_10642671856363_prime : Nat.Prime 10642671856363 :=
  primeFromLucas 10642671856363 2 [(2, 1), (3, 1), (7, 1), (13, 1), (19492072997, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_7_prime
    · exact p_13_prime
    · exact p_19492072997_prime
  )

private theorem p_265604097963689_prime : Nat.Prime 265604097963689 :=
  primeFromLucas 265604097963689 3 [(2, 3), (11, 1), (47, 1), (64217625233, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_11_prime
    · exact p_47_prime
    · exact p_64217625233_prime
  )

private theorem p_90845846965914569_prime : Nat.Prime 90845846965914569 :=
  primeFromLucas 90845846965914569 3 [(2, 3), (11, 1), (97, 1), (10642671856363, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_11_prime
    · exact p_97_prime
    · exact p_10642671856363_prime
  )

private theorem p_191126551339456157_prime : Nat.Prime 191126551339456157 :=
  primeFromLucas 191126551339456157 2 [(2, 2), (127, 1), (227, 1), (4583, 1), (361644277, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_127_prime
    · exact p_227_prime
    · exact p_4583_prime
    · exact p_361644277_prime
  )

private theorem p_6416623862896477837609_prime : Nat.Prime 6416623862896477837609 :=
  primeFromLucas 6416623862896477837609 11 [(2, 3), (3, 4), (109, 1), (90845846965914569, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_3_prime
    · exact p_109_prime
    · exact p_90845846965914569_prime
  )

private theorem p_25922377757073309993713_prime : Nat.Prime 25922377757073309993713 :=
  primeFromLucas 25922377757073309993713 3 [(2, 4), (7, 2), (11, 1), (11317, 1), (265604097963689, 1)] (by decide +kernel) (by decide) (fun qk hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_7_prime
    · exact p_11_prime
    · exact p_11317_prime
    · exact p_265604097963689_prime
  )

private theorem witness_1 : OMA.S_oeis_a353008.IsWitness 1 1 :=
  witness_from_factors 1 1 [(2, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by rw [List.mem_singleton] at hx; subst hx; exact p_2_prime)

private theorem witness_2 : OMA.S_oeis_a353008.IsWitness 2 3 :=
  witness_from_factors 2 3 [(2, 1), (5, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
  )

private theorem witness_3 : OMA.S_oeis_a353008.IsWitness 3 7 :=
  witness_from_factors 3 7 [(2, 1), (5, 2)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
  )

private theorem witness_4 : OMA.S_oeis_a353008.IsWitness 4 13 :=
  witness_from_factors 4 13 [(2, 1), (5, 1), (17, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_17_prime
  )

private theorem witness_5 : OMA.S_oeis_a353008.IsWitness 5 182 :=
  witness_from_factors 5 182 [(5, 4), (53, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_5_prime
    · exact p_53_prime
  )

private theorem witness_6 : OMA.S_oeis_a353008.IsWitness 6 43 :=
  witness_from_factors 6 43 [(2, 1), (5, 2), (37, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_37_prime
  )

private theorem witness_7 : OMA.S_oeis_a353008.IsWitness 7 1068 :=
  witness_from_factors 7 1068 [(5, 6), (73, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_5_prime
    · exact p_73_prime
  )

private theorem witness_8 : OMA.S_oeis_a353008.IsWitness 8 47 :=
  witness_from_factors 8 47 [(2, 1), (5, 1), (13, 1), (17, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_13_prime
    · exact p_17_prime
  )

private theorem witness_9 : OMA.S_oeis_a353008.IsWitness 9 268 :=
  witness_from_factors 9 268 [(5, 2), (13, 2), (17, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_5_prime
    · exact p_13_prime
    · exact p_17_prime
  )

private theorem witness_10 : OMA.S_oeis_a353008.IsWitness 10 443 :=
  witness_from_factors 10 443 [(2, 1), (5, 4), (157, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_157_prime
  )

private theorem witness_11 : OMA.S_oeis_a353008.IsWitness 11 15905182 :=
  witness_from_factors 11 15905182 [(5, 10), (25904621, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_5_prime
    · exact p_25904621_prime
  )

private theorem witness_12 : OMA.S_oeis_a353008.IsWitness 12 157 :=
  witness_from_factors 12 157 [(2, 1), (5, 2), (17, 1), (29, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_17_prime
    · exact p_29_prime
  )

private theorem witness_13 : OMA.S_oeis_a353008.IsWitness 13 1832311432 :=
  witness_from_factors 13 1832311432 [(5, 12), (13751767793, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_5_prime
    · exact p_13751767793_prime
  )

private theorem witness_14 : OMA.S_oeis_a353008.IsWitness 14 14557 :=
  witness_from_factors 14 14557 [(2, 1), (5, 6), (6781, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_6781_prime
  )

private theorem witness_15 : OMA.S_oeis_a353008.IsWitness 15 16432 :=
  witness_from_factors 15 16432 [(5, 4), (41, 2), (257, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_5_prime
    · exact p_41_prime
    · exact p_257_prime
  )

private theorem witness_16 : OMA.S_oeis_a353008.IsWitness 16 307 :=
  witness_from_factors 16 307 [(2, 1), (5, 3), (13, 1), (29, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_13_prime
    · exact p_29_prime
  )

private theorem witness_17 : OMA.S_oeis_a353008.IsWitness 17 255250280182 :=
  witness_from_factors 17 255250280182 [(5, 16), (426984770981, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_5_prime
    · exact p_426984770981_prime
  )

private theorem witness_18 : OMA.S_oeis_a353008.IsWitness 18 1407 :=
  witness_from_factors 18 1407 [(2, 1), (5, 2), (17, 2), (137, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_17_prime
    · exact p_137_prime
  )

private theorem witness_19 : OMA.S_oeis_a353008.IsWitness 19 355101282318 :=
  witness_from_factors 19 355101282318 [(5, 18), (33055551181, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_5_prime
    · exact p_33055551181_prime
  )

private theorem witness_20 : OMA.S_oeis_a353008.IsWitness 20 3307 :=
  witness_from_factors 20 3307 [(2, 1), (5, 4), (13, 1), (673, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_13_prime
    · exact p_673_prime
  )

private theorem witness_21 : OMA.S_oeis_a353008.IsWitness 21 92682 :=
  witness_from_factors 21 92682 [(5, 6), (13, 2), (3253, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_5_prime
    · exact p_13_prime
    · exact p_3253_prime
  )

private theorem witness_22 : OMA.S_oeis_a353008.IsWitness 22 3626068 :=
  witness_from_factors 22 3626068 [(5, 10), (37, 1), (36389, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_5_prime
    · exact p_37_prime
    · exact p_36389_prime
  )

private theorem witness_23 : OMA.S_oeis_a353008.IsWitness 23 21346690797155182 :=
  witness_from_factors 23 21346690797155182 [(5, 22), (191126551339456157, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_5_prime
    · exact p_191126551339456157_prime
  )

private theorem witness_24 : OMA.S_oeis_a353008.IsWitness 24 993 :=
  witness_from_factors 24 993 [(2, 1), (5, 2), (13, 1), (37, 1), (41, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_13_prime
    · exact p_37_prime
    · exact p_41_prime
  )

private theorem witness_25 : OMA.S_oeis_a353008.IsWitness 25 313932 :=
  witness_from_factors 25 313932 [(5, 4), (13, 4), (5521, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_5_prime
    · exact p_13_prime
    · exact p_5521_prime
  )

private theorem witness_26 : OMA.S_oeis_a353008.IsWitness 26 120813568 :=
  witness_from_factors 26 120813568 [(5, 12), (13, 1), (4598837, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact p_5_prime
    · exact p_13_prime
    · exact p_4598837_prime
  )

private theorem witness_27 : OMA.S_oeis_a353008.IsWitness 27 51982 :=
  witness_from_factors 27 51982 [(5, 2), (13, 2), (17, 2), (2213, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_5_prime
    · exact p_13_prime
    · exact p_17_prime
    · exact p_2213_prime
  )

private theorem witness_28 : OMA.S_oeis_a353008.IsWitness 28 16693 :=
  witness_from_factors 28 16693 [(2, 1), (5, 6), (37, 1), (241, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_37_prime
    · exact p_241_prime
  )

private theorem witness_29 : OMA.S_oeis_a353008.IsWitness 29 982692130687379186432 :=
  witness_from_factors 29 982692130687379186432 [(5, 28), (25922377757073309993713, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_5_prime
    · exact p_25922377757073309993713_prime
  )

private theorem witness_30 : OMA.S_oeis_a353008.IsWitness 30 2943 :=
  witness_from_factors 30 2943 [(2, 1), (5, 4), (13, 2), (41, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_13_prime
    · exact p_41_prime
  )

private theorem witness_31 : OMA.S_oeis_a353008.IsWitness 31 2444574943897581751068 :=
  witness_from_factors 31 2444574943897581751068 [(5, 30), (6416623862896477837609, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact p_5_prime
    · exact p_6416623862896477837609_prime
  )

private theorem witness_32 : OMA.S_oeis_a353008.IsWitness 32 2163 :=
  witness_from_factors 32 2163 [(2, 1), (5, 1), (13, 1), (17, 1), (29, 1), (73, 1)] (by decide) (by decide) (by decide) (by decide) (fun qf hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p_2_prime
    · exact p_5_prime
    · exact p_13_prime
    · exact p_17_prime
    · exact p_29_prime
    · exact p_73_prime
  )

end OEIS_A353008

open OEIS_A353008 in
theorem OMA.solution : OMA.R_oeis_a353008_R1.H1 := by
  intro n h1 h32
  match n, h1, h32 with
  | 1, _, _ => exact ⟨1, witness_1⟩
  | 2, _, _ => exact ⟨3, witness_2⟩
  | 3, _, _ => exact ⟨7, witness_3⟩
  | 4, _, _ => exact ⟨13, witness_4⟩
  | 5, _, _ => exact ⟨182, witness_5⟩
  | 6, _, _ => exact ⟨43, witness_6⟩
  | 7, _, _ => exact ⟨1068, witness_7⟩
  | 8, _, _ => exact ⟨47, witness_8⟩
  | 9, _, _ => exact ⟨268, witness_9⟩
  | 10, _, _ => exact ⟨443, witness_10⟩
  | 11, _, _ => exact ⟨15905182, witness_11⟩
  | 12, _, _ => exact ⟨157, witness_12⟩
  | 13, _, _ => exact ⟨1832311432, witness_13⟩
  | 14, _, _ => exact ⟨14557, witness_14⟩
  | 15, _, _ => exact ⟨16432, witness_15⟩
  | 16, _, _ => exact ⟨307, witness_16⟩
  | 17, _, _ => exact ⟨255250280182, witness_17⟩
  | 18, _, _ => exact ⟨1407, witness_18⟩
  | 19, _, _ => exact ⟨355101282318, witness_19⟩
  | 20, _, _ => exact ⟨3307, witness_20⟩
  | 21, _, _ => exact ⟨92682, witness_21⟩
  | 22, _, _ => exact ⟨3626068, witness_22⟩
  | 23, _, _ => exact ⟨21346690797155182, witness_23⟩
  | 24, _, _ => exact ⟨993, witness_24⟩
  | 25, _, _ => exact ⟨313932, witness_25⟩
  | 26, _, _ => exact ⟨120813568, witness_26⟩
  | 27, _, _ => exact ⟨51982, witness_27⟩
  | 28, _, _ => exact ⟨16693, witness_28⟩
  | 29, _, _ => exact ⟨982692130687379186432, witness_29⟩
  | 30, _, _ => exact ⟨2943, witness_30⟩
  | 31, _, _ => exact ⟨2444574943897581751068, witness_31⟩
  | 32, _, _ => exact ⟨2163, witness_32⟩
  | 0, h1, _ => omega
  | n + 33, _, h32 => omega
