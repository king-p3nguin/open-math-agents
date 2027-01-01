import OMAStatements.S_maximum_seven_qubit_distance_two_code

-- SPDX-License-Identifier: Apache-2.0
-- Source of the imported definitions: https://github.com/lefttosolve2/open-math-agents/blob/efd159a31be867ac39d9dc16d1c0c4b326e59832/statements/maximum-seven-qubit-distance-two-code.lean
-- No use of the imported proposition main. The end of this file audits the axioms.

/-!
# Two-site saturation above rank 24

This file follows Theorem 1 of Qingyun Qian and Huai-Ming Yu
(https://github.com/OpenRSI-Foundation/physics-commons/issues/3922).
The proof below uses adjugates and never divides by a marginal eigenvalue.
The trace argument follows the H3 solution of @huurou in open-math-agents.
-/
open Matrix
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair

abbrev D := Fin 32
abbrev B := Fin 2
abbrev Q := Matrix B B ℂ
abbrev Sq (α : Type) := Matrix α α ℂ
variable {L : Type} [Fintype L]

theorem trace_rank (P : Sq L) (hi : P * P = P) : P.trace = (P.rank : ℂ) := by
  classical
  have hp : LinearMap.IsProj (LinearMap.range P.mulVecLin) P.mulVecLin :=
    (LinearMap.isProj_range_iff_isIdempotentElem P.mulVecLin).mpr <| by
      change P.mulVecLin.comp P.mulVecLin = P.mulVecLin
      rw [← Matrix.mulVecLin_mul, hi]
  rw [Matrix.rank]
  exact (Matrix.trace_toLin'_eq P).symm.trans hp.trace

theorem small_aux {S : Sq L} {a : ℂ} {k : ℕ} (ha : 0 ≤ a)
    (hs : Sᴴ = S) (hi : S * S = a • S) (ht : S.trace = a * k) :
    S.PosSemidef ∧ S.rank ≤ k := by
  by_cases h : a = 0
  · have hz : S = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by rw [hs, hi, h, zero_smul])
    rw [hz, rank_zero]
    exact ⟨PosSemidef.zero, Nat.zero_le _⟩
  have ps : S.PosSemidef := by
    have hm := (posSemidef_conjTranspose_mul_self S).smul (inv_nonneg.mpr ha)
    rwa [hs, hi, inv_smul_smul₀ h] at hm
  have eq : (a⁻¹ • S) * (a⁻¹ • S) = a⁻¹ • S := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hi, inv_smul_smul₀ h]
  have t := trace_rank _ eq
  rw [trace_smul, ht, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero h)),
    smul_eq_mul, inv_mul_cancel_left₀ h] at t
  exact ⟨ps, le_of_eq (by exact_mod_cast t.symm)⟩

theorem adj_pos {b : Q} (hb : b.PosSemidef) : b.adjugate.PosSemidef := by
  let J : Q := !![0, -1; 1, 0]
  have he : Jᴴ * bᵀ * J = b.adjugate := by
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
  exact he ▸ hb.transpose.conjTranspose_mul_mul_same J

theorem adj_trace (b : Q) : b.adjugate.trace = b.trace := by
  simp [Matrix.adjugate_fin_two, Matrix.trace, Fin.sum_univ_two, add_comm]

theorem factor_adj {b : Q} (hb : b.PosSemidef) : ∃ Y : Q, Yᴴ * Y = b.adjugate := by
  have h := (adj_pos hb).nonneg
  refine ⟨CFC.sqrt b.adjugate, ?_⟩
  have hu : (CFC.sqrt b.adjugate)ᴴ = CFC.sqrt b.adjugate :=
    IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg b.adjugate)
  rw [hu, CFC.sqrt_mul_sqrt_self _ h]

def gap (X : Matrix (B × D) (B × L) ℂ) (P : Sq L) (a : Q) : Sq (B × D) :=
  a.det • (1 : Sq (B × D)) - X * (a.adjugate ⊗ₖ P) * Xᴴ

theorem gap_id (X : Matrix (B × D) (B × L) ℂ) (P : Sq L) (a : Q)
    (hP : Pᴴ = P) (hI : P * P = P) (ht : P.trace = 25)
    (ha : a.PosSemidef) (hx : Xᴴ * X = a ⊗ₖ P) :
    let H := gap X P a
    Hᴴ = H ∧ H * H = a.det • H ∧ H.trace = a.det * 14 := by
  let M := a.adjugate ⊗ₖ P
  have hm : Mᴴ = M := by
    unfold M
    rw [conjTranspose_kronecker, adjugate_conjTranspose, ha.isHermitian.eq, hP]
  have he : M * (Xᴴ * X) = a.det • ((1 : Q) ⊗ₖ P) := by
    unfold M
    rw [hx, ← mul_kronecker_mul, adjugate_mul, hI, smul_kronecker]
  have hk : M * (Xᴴ * X) * M = a.det • M := by
    rw [he, Matrix.smul_mul]
    unfold M
    rw [← mul_kronecker_mul, one_mul, hI]
  let U := X * M * Xᴴ
  have hui : U * U = a.det • U := by
    unfold U
    calc
      _ = X * (M * (Xᴴ * X) * M) * Xᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hk, Matrix.mul_smul, Matrix.smul_mul]
  have hut : U.trace = a.det * 50 := by
    unfold U
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm, he,
      trace_smul, trace_kronecker, ht, trace_one]
    norm_num [B]
  have hu : Uᴴ = U := by
    unfold U
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul, hm, Matrix.mul_assoc]
  change (a.det • (1 : Sq (B × D)) - U)ᴴ = _ ∧ _ ∧ _
  have hs := IsSelfAdjoint.of_nonneg ha.det_nonneg
  dsimp only [gap]
  change _ = a.det • (1 : Sq (B × D)) - U ∧
      (a.det • 1 - U) * (a.det • 1 - U) = a.det • (a.det • 1 - U) ∧
      (a.det • 1 - U).trace = a.det * 14
  refine ⟨?_, ?_, ?_⟩
  · rw [conjTranspose_sub, hu, conjTranspose_smul, hs, conjTranspose_one]
  · rw [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.one_mul, mul_sub, Matrix.mul_smul, Matrix.mul_one, hui, sub_self, sub_zero, smul_sub]
  · rw [trace_sub, hut, trace_smul, trace_one, smul_eq_mul]
    norm_num [B, D]
    ring

end SevenPair
end

open Matrix
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair

variable {L : Type} [Fintype L]

def lift (Y : Q) : Matrix (B × B × D) D ℂ :=
  of fun i x => if i.2.2 = x then Y i.1 i.2.1 else 0

def contract (W : Q) (A : Sq (B × D)) : Sq D :=
  of fun x y => ∑ j : B, ∑ k : B, W j k * A (j,x) (k,y)

theorem lift_eval (Y : Q) (A : Sq (B × D)) :
    (lift Y)ᴴ * ((1 : Q) ⊗ₖ A) * lift Y = contract (Yᴴ * Y) A := by
  ext x y
  rw [Matrix.mul_assoc]
  simp only [lift, contract, of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, kronecker_apply, Matrix.one_apply, apply_ite (star : ℂ → ℂ), star_zero]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp [B, Fin.sum_univ_two]
  ring

theorem contract_sub (W : Q) (A A' : Sq (B × D)) :
    contract W (A - A') = contract W A - contract W A' := by
  ext x y
  simp [contract, mul_sub, Finset.sum_sub_distrib]

theorem contract_smul_one (W : Q) (h : W.trace = 1) (d : ℂ) :
    contract W (d • (1 : Sq (B × D))) = d • (1 : Sq D) := by
  ext x y
  simp only [contract, of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases he : x = y
  · subst y
    simpa [Matrix.trace, mul_ite, add_mul] using congrArg (fun t => t * d) h
  · simp [he]

theorem small_contract (X : Matrix (B × D) (B × L) ℂ) (P : Sq L) (a b : Q)
    (hP : Pᴴ = P) (hI : P * P = P) (ht : P.trace = 25)
    (ha : a.PosSemidef) (hb : b.PosSemidef) (hx : Xᴴ * X = a ⊗ₖ P) :
    (contract b.adjugate (gap X P a)).PosSemidef ∧
      (contract b.adjugate (gap X P a)).rank ≤ 28 := by
  obtain ⟨Y,hY⟩ := factor_adj hb
  rw [← hY, ← lift_eval]
  obtain ⟨hs,hi,htt⟩ := gap_id X P a hP hI ht ha hx
  let T := (1 : Q) ⊗ₖ gap X P a
  have h1 : Tᴴ = T := by
    unfold T
    rw [conjTranspose_kronecker, conjTranspose_one, hs]
  have h2 : T * T = a.det • T := by
    unfold T
    rw [← mul_kronecker_mul, one_mul, hi, kronecker_smul]
  have h3 : T.trace = a.det * (↑(28 : ℕ) : ℂ) := by
    unfold T
    rw [trace_kronecker, trace_one, htt]
    norm_num [B]
    ring
  obtain ⟨hpos, hsmall⟩ := small_aux (k := 28) ha.det_nonneg h1 h2 h3
  exact ⟨hpos.conjTranspose_mul_mul_same _,
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans hsmall)⟩

def exchange (X : Matrix (B × D) (B × L) ℂ) : Matrix (B × D) (B × L) ℂ :=
  of fun j i => X (i.1,j.2) (j.1,i.2)

theorem contract_exchange (X : Matrix (B × D) (B × L) ℂ) (P : Sq L) (a b : Q) :
    contract b (X * (a ⊗ₖ P) * Xᴴ) =
      contract a (exchange X * (b ⊗ₖ P) * (exchange X)ᴴ) := by
  ext x y
  simp only [contract, Matrix.mul_apply, Fintype.sum_prod_type, of_apply, exchange,
    Matrix.conjTranspose_apply, kronecker_apply, Finset.sum_mul, Finset.mul_sum]
  simp only [B, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem det_le_of_contract {T : Sq D} {p q : ℂ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hsmall : (p • (1 : Sq D) - T).rank ≤ 28)
    (hps : (q • (1 : Sq D) - T).PosSemidef) : p ≤ q := by
  have he : p.im = q.im :=
    (Complex.nonneg_iff.mp hp).2.symm.trans (Complex.nonneg_iff.mp hq).2
  refine Complex.le_def.mpr ⟨?_, he⟩
  by_contra! hn
  have ht : 0 < p - q := sub_pos.mpr (Complex.lt_def.mpr ⟨hn, he.symm⟩)
  have hd := (PosDef.one.smul ht).add_posSemidef hps
  rw [sub_smul, ← add_sub_assoc, sub_add_cancel] at hd
  have := hsmall
  rw [rank_of_det_ne_zero hd.det_pos.ne'] at this
  norm_num [D] at this

theorem equal_determinants (X : Matrix (B × D) (B × L) ℂ) (P : Sq L) (a b : Q)
    (hP : Pᴴ = P) (hI : P * P = P) (ht : P.trace = 25)
    (ha : a.PosSemidef) (hb : b.PosSemidef) (hta : a.trace = 1) (htb : b.trace = 1)
    (hx : Xᴴ * X = a ⊗ₖ P) (hy : (exchange X)ᴴ * exchange X = b ⊗ₖ P) :
    a.det = b.det := by
  have h := small_contract X P a b hP hI ht ha hb hx
  have g := small_contract (exchange X) P b a hP hI ht hb ha hy
  unfold gap at h g
  rw [contract_sub, contract_smul_one _ ((adj_trace _).trans htb), contract_exchange] at h
  rw [contract_sub, contract_smul_one _ ((adj_trace _).trans hta)] at g
  exact le_antisymm (det_le_of_contract ha.det_nonneg hb.det_nonneg h.2 g.1)
    (det_le_of_contract hb.det_nonneg ha.det_nonneg g.2 h.1)

end SevenPair
end

open Matrix OMA.S_maximum_seven_qubit_distance_two_code
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair
abbrev S := Fin 7
abbrev Grid := B × B × D
abbrev GridMap := Grid ≃ Bits

def Good (i : S) (e : GridMap) : Prop :=
  (∀ u, e u i = u.1) ∧
    ∀ u v, (∀ k, k ≠ i → e u k = e v k) ↔ u.2 = v.2

def turn : Grid ≃ Grid :=
  ⟨fun p => (p.2.1,p.1,p.2.2),fun p => (p.2.1,p.1,p.2.2),
    fun _ => rfl,fun _ => rfl⟩

theorem layout (i j : S) (hij : i ≠ j) :
    ∃ e : GridMap, Good i e ∧ Good j (turn.trans e) := by
  let R := {k : S // k ≠ i ∧ k ≠ j} → B
  let e : Bits ≃ B × B × R := {
    toFun := fun x => (x i, x j, fun k => x k.val)
    invFun := fun u k => if h : k = i then u.1 else if h' : k = j then u.2.1 else
      u.2.2 ⟨k,h,h'⟩
    left_inv := by
      intro x
      funext k
      dsimp only
      split_ifs with hi hj
      · exact congrArg x hi.symm
      · exact congrArg x hj.symm
      · rfl
    right_inv := by
      rintro ⟨x,y,z⟩
      simp only [hij.symm, ↓reduceDIte]
      congr 2
      funext k
      simp [k.property.1, k.property.2]
  }
  have card : Fintype.card D = Fintype.card R := by
    have t := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_prod] at t
    norm_num [Bits, Fintype.card_fun, B] at t
    norm_num [D]
    omega
  let h := Fintype.equivOfCardEq card
  let f : GridMap := (Equiv.prodCongr (Equiv.refl B)
    (Equiv.prodCongr (Equiv.refl B) h)).trans e.symm
  have fi (u) : f u i = u.1 := by simp [f,e]
  have fj (u) : f u j = u.2.1 := by simp [f,e,hij.symm]
  have fv (u) (k : S) (h1 : k ≠ i) (h2 : k ≠ j) :
      f u k = h u.2.2 ⟨k,h1,h2⟩ := by simp [f,e,h1,h2]
  refine ⟨f, ⟨fi, ?_⟩, ⟨fun u => fj (turn u), ?_⟩⟩
  · intro u v
    constructor
    · intro ht
      refine Prod.ext ((fj u).symm.trans ((ht j hij.symm).trans (fj v))) (h.injective ?_)
      funext k
      rw [← fv u k.val k.property.1 k.property.2, ← fv v k.val k.property.1 k.property.2]
      exact ht k.val k.property.1
    · intro t k hk
      by_cases hk' : k = j
      · rw [hk',fj,fj,t]
      rw [fv u k hk hk', fv v k hk hk', t]
  · intro u v
    change (∀ k, k ≠ j → f (turn u) k = f (turn v) k) ↔ _
    constructor
    · intro ht
      refine Prod.ext ((fi (turn u)).symm.trans ((ht i hij).trans (fi (turn v)))) (h.injective ?_)
      funext k
      exact (fv (turn u) k.val k.property.1 k.property.2).symm.trans
        ((ht k.val k.property.2).trans (fv (turn v) k.val k.property.1 k.property.2))
    · intro t k hk
      by_cases hk' : k = i
      · simp only [hk',fi,turn,Equiv.coe_fn_mk,t]
      rw [fv (turn u) k hk' hk, fv (turn v) k hk' hk]
      simp only [turn,Equiv.coe_fn_mk,t]

end SevenPair
end

open Matrix OMA.S_maximum_seven_qubit_distance_two_code
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair

def cell (a c : B) : Q := of fun r s => if r = a ∧ s = c then 1 else 0

def Marginal (P : CodeOp) (i : S) (a : Q) : Prop :=
  ∀ r s, P * atSite i (cell r s) * P = a r s • P

theorem at_one (i : S) : atSite i 1 = 1 := by
  ext x y
  by_cases h : ∀ k : Fin 7, k ≠ i → x k = y k
  · have he : x i = y i ↔ x = y := by
      refine ⟨fun eq => funext fun k => ?_, fun eq => congrFun eq i⟩
      by_cases u : k = i
      · exact u.symm ▸ eq
      exact h k u
    simp only [atSite, of_apply, if_pos h, Matrix.one_apply, he]
  · have hxy : x ≠ y := fun u => h (fun k _ => congrFun u k)
    simp [atSite, h, Matrix.one_apply, hxy]

theorem combo (i : S) (p x y z : ℂ) :
    atSite i (p • (1 : Q) + x • pauliX + y • pauliY + z • pauliZ) =
      p • (1 : CodeOp) + x • atSite i pauliX + y • atSite i pauliY + z • atSite i pauliZ := by
  rw [← at_one i]
  ext u v
  by_cases h : ∀ k : Fin 7, k ≠ i → u k = v k
  · simp only [atSite, of_apply, if_pos h, Matrix.smul_apply, Matrix.add_apply]
  · simp [atSite, h]

theorem make_marginal {P : CodeOp} (hi : P * P = P) (hd : detects P) (i : S) :
    ∃ a : Q, Marginal P i a ∧ a.trace = 1 := by
  obtain ⟨x,hx⟩ := hd i pauliX (.inl rfl)
  obtain ⟨y,hy⟩ := hd i pauliY (.inr (.inl rfl))
  obtain ⟨z,hz⟩ := hd i pauliZ (.inr (.inr rfl))
  have E (r s : B) (p q t u : ℂ)
      (hc : cell r s = p • (1 : Q) + q • pauliX + t • pauliY + u • pauliZ) :
      P * atSite i (cell r s) * P = (p + q*x + t*y + u*z) • P := by
    rw [hc, combo]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hi, hx, hy, hz, smul_smul, add_smul]
  let I := Complex.I
  refine ⟨!![1/2+0*x+0*y+1/2*z, 0+1/2*x+(I/2)*y+0*z;
    0+1/2*x+(-I/2)*y+0*z, 1/2+0*x+0*y+(-1/2)*z], ?_, ?_⟩
  · intro r s
    fin_cases r <;> fin_cases s <;> apply E <;> ext j k <;>
      fin_cases j <;> fin_cases k <;>
      norm_num [cell, pauliX, pauliY, pauliZ, I, Matrix.one_apply,
        div_mul_eq_mul_div, Complex.I_mul_I]
  · simp [trace, Fin.sum_univ_two]
    ring

def flatten (e : GridMap) (P : CodeOp) : Matrix (B × D) (B × Bits) ℂ :=
  Matrix.of fun t w => P (e (w.1,t)) w.2

theorem flatten_turn (e : GridMap) (P : CodeOp) :
    flatten (turn.trans e) P = exchange (flatten e P) := rfl

theorem gram {P : CodeOp} {a : Q} {i : S} {e : GridMap}
    (hp : Pᴴ = P) (hm : Marginal P i a) (he : Good i e) :
    (flatten e P)ᴴ * flatten e P = a ⊗ₖ P := by
  have elt (u v : Grid) (r s : B) :
      atSite i (cell r s) (e u) (e v) =
        if u.2 = v.2 then if u.1 = r ∧ v.1 = s then 1 else 0 else 0 := by
    simp only [atSite, of_apply, he.2, he.1, cell]
  ext ⟨r,x⟩ ⟨s,y⟩
  rw [kronecker_apply]
  change _ = (a r s • P) x y
  have mid (u : Grid) :
      (atSite i (cell r s) * P) (e u) y = if u.1 = r then P (e (s,u.2)) y else 0 := by
    rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    by_cases t : u.1 = r <;> simp [elt, t, ite_mul]
  have hs (u v : Bits) : star (P u v) = P v u := congrFun (congrFun hp v) u
  rw [← hm r s, Matrix.mul_assoc]
  conv_rhs => rw [Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [mid, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Matrix.mul_apply, flatten, conjTranspose_apply, of_apply, hs]

theorem marginal_psd {P : CodeOp} {a : Q} {e : GridMap}
    (hp : Pᴴ = P) (hi : P * P = P) (ht : P.trace = 25)
    (h : (flatten e P)ᴴ * flatten e P = a ⊗ₖ P) : a.PosSemidef := by
  have pos : P.PosSemidef := by
    have t := posSemidef_conjTranspose_mul_self P
    rwa [hp,hi] at t
  have hx : ∃ x, P x x ≠ 0 := by
    by_contra! he
    simp [trace, he] at ht
  obtain ⟨x,hx⟩ := hx
  have z := posSemidef_conjTranspose_mul_self (flatten e P)
  rw [h] at z
  have k := (z.submatrix (fun u => (u,x))).smul (inv_nonneg.mpr (pos.diag_nonneg (i := x)))
  have eg : (P x x)⁻¹ • (a ⊗ₖ P).submatrix (fun u => (u,x)) (fun u => (u,x)) = a := by
    ext i j
    simp only [Matrix.smul_apply, submatrix_apply, kronecker_apply, smul_eq_mul]
    rw [mul_comm (a i j), inv_mul_cancel_left₀ hx]
  rwa [eg] at k

end SevenPair
end

open Matrix OMA.S_maximum_seven_qubit_distance_two_code
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair

/-- Two sites have the same contracted complement, with a kernel of dimension at least four. -/
def PairWitness (P : CodeOp) (i j : S) (a b : Q) : Prop :=
  ∃ e : GridMap, Good i e ∧ Good j (turn.trans e) ∧
    ∃ H : Sq D, H.PosSemidef ∧ H.rank ≤ 28 ∧
      4 ≤ Module.finrank ℂ (LinearMap.ker H.mulVecLin) ∧
      contract b.adjugate (gap (flatten e P) P a) = H ∧
      contract a.adjugate (gap (flatten (turn.trans e) P) P b) = H

/-- A uniform consequence of the exact hypotheses of the seven-qubit problem.
The matrix a is the transpose of the reduced density matrix in the bit basis. -/
theorem uniform {P : CodeOp} (hp : Pᴴ = P) (hi : P * P = P) (hr : P.rank = 25)
    (hd : detects P) :
    ∃ a : S → Q,
      (∀ i, Marginal P i (a i) ∧ (a i).trace = 1 ∧ (a i).PosSemidef) ∧
      (∀ i j, (a i).charpoly = (a j).charpoly) ∧
      ∀ i j, i ≠ j → PairWitness P i j (a i) (a j) := by
  have ht : P.trace = 25 := by rw [trace_rank P hi, hr]; norm_num
  choose a ha hat using make_marginal hi hd
  have hv (i : S) : (a i).PosSemidef := by
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨e,hei,_⟩ := layout i j hj.symm
    exact marginal_psd hp hi ht (gram hp (ha i) hei)
  have both (i j : S) (h : i ≠ j) :
      (a i).det = (a j).det ∧ PairWitness P i j (a i) (a j) := by
    obtain ⟨e,hei,hej⟩ := layout i j h
    have hx := gram hp (ha i) hei
    have hy := gram hp (ha j) hej
    rw [flatten_turn] at hy
    have eq := equal_determinants _ _ _ _ hp hi ht (hv i) (hv j) (hat i) (hat j) hx hy
    have hsmall := small_contract (flatten e P) P (a i) (a j) hp hi ht (hv i) (hv j) hx
    let H := contract (a j).adjugate (gap (flatten e P) P (a i))
    have hrs : H.rank ≤ 28 := hsmall.2
    have dim := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    change H.rank + _ = _ at dim
    rw [Module.finrank_pi, Fintype.card_fin] at dim
    refine ⟨eq, e, hei, hej, H, hsmall.1, hrs, by omega, rfl, ?_⟩
    unfold H gap
    rw [flatten_turn, contract_sub, contract_sub,
      contract_smul_one _ ((adj_trace _).trans (hat i)),
      contract_smul_one _ ((adj_trace _).trans (hat j)), eq, contract_exchange (flatten e P)]
  refine ⟨a, fun i => ⟨ha i,hat i,hv i⟩, ?_, fun i j h => (both i j h).2⟩
  intro i j
  by_cases h : i = j
  · rw [h]
  rw [charpoly_fin_two, charpoly_fin_two, hat, hat, (both i j h).1]

end SevenPair
end

open Matrix OMA.S_maximum_seven_qubit_distance_two_code
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair

def block (e : GridMap) (P : CodeOp) (t : B) : Matrix (B × D) Bits ℂ :=
  Matrix.of fun w x => P (e (t,w)) x

theorem factor_rows {i : S} {P : CodeOp} {a : Q} (hp : Pᴴ = P)
    (hm : Marginal P i a) (hz : a.det = 0)
    (s : B) (hs : a s s ≠ 0) (u v : Bits) (hv : v i = s)
    (hu : ∀ k, k ≠ i → v k = u k) :
    ∃ c : ℂ, ∀ x, P u x = c * P v x := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨e,hei,_⟩ := layout i j hj.symm
  have g := gram hp hm hei
  have gb (t r : B) : (block e P t)ᴴ * block e P r = a t r • P := by
    ext x y
    exact congrFun (congrFun g (t,x)) (r,y)
  obtain ⟨⟨t,z⟩,rfl⟩ := e.surjective u
  obtain ⟨⟨l,w⟩,rfl⟩ := e.surjective v
  have hw : w = z := (hei.2 _ _).mp hu
  have hl : l = s := (hei.1 _).symm.trans hv
  subst w l
  have eq : a s s * a t t = a s t * a t s := by
    rw [det_fin_two] at hz
    fin_cases s <;> fin_cases t
    · rfl
    · exact sub_eq_zero.mp hz
    · exact (mul_comm _ _).trans ((sub_eq_zero.mp hz).trans (mul_comm _ _))
    · rfl
  let N := a s s • block e P t - a s t • block e P s
  have h0 : (block e P s)ᴴ * N = 0 := by
    unfold N
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, gb, gb, smul_smul,
      smul_smul, mul_comm (a s s), sub_self]
  have h1 : (block e P t)ᴴ * N = 0 := by
    unfold N
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, gb, gb, smul_smul,
      smul_smul, eq, sub_self]
  have hn : N = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by
    conv_lhs => lhs; unfold N
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.smul_mul, h0, h1, smul_zero, smul_zero, sub_self])
  have eN : a s s • block e P t = a s t • block e P s := sub_eq_zero.mp hn
  refine ⟨(a s s)⁻¹ * a s t, fun x => ?_⟩
  have ex : a s s * P (e (t,z)) x = a s t * P (e (s,z)) x :=
    congrFun (congrFun eN z) x
  rw [mul_assoc, ← ex, inv_mul_cancel_left₀ hs]

theorem marginal_nonsingular {P : CodeOp} (hp : Pᴴ = P) (hr : P.rank = 25)
    {a : S → Q} (hm : ∀ i, Marginal P i (a i)) (ht : ∀ i, (a i).trace = 1)
    (hc : ∀ i j, (a i).det = (a j).det) (j : S) : (a j).det ≠ 0 := by
  intro h
  have ht' (i : S) : ∃ s, a i s s ≠ 0 := by
    by_contra! hn
    have t := ht i
    simp [trace,hn] at t
  choose v hv using ht'
  let part (s : Finset S) (u : Bits) : Bits := fun k => if k ∈ s then v k else u k
  have step (u : Bits) (s : Finset S) : ∃ c : ℂ, ∀ x, P u x = c * P (part s u) x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp [part]⟩
    | @insert i s _ ih =>
      obtain ⟨c,t⟩ := ih
      obtain ⟨d,w⟩ := factor_rows hp (hm i) ((hc i j).trans h) _ (hv i) (part s u)
        (part (insert i s) u) (by simp [part]) (by intro k hk; simp [part,hk])
      exact ⟨c*d, fun x => by rw [t,w,mul_assoc]⟩
  have st (u : Bits) : ∃ c : ℂ, ∀ x, P u x = c * P v x := by
    simpa [part] using step u Finset.univ
  choose c t using st
  have pf : P = vecMulVec c (P v) := by ext i x; exact t i x
  have hl : P.rank ≤ 1 := pf.symm ▸ rank_vecMulVec_le c (P v)
  omega

end SevenPair
end

open Matrix OMA.S_maximum_seven_qubit_distance_two_code
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair

def Saturates (A : Sq (B × D)) (z : D → ℂ) : Prop :=
  ∀ t : B, ∀ x : B × D, ∑ d, A x (t,d) * z d = 0

theorem uncontract {b : Q} (hb : b.PosSemidef) (hn : b.det ≠ 0)
    {A : Sq (B × D)} {d : ℂ} (ha : Aᴴ = A) (hi : A * A = d • A)
    {z : D → ℂ} (hz : contract b.adjugate A *ᵥ z = 0) :
    Saturates A z := by
  obtain ⟨Y,hY⟩ := factor_adj hb
  rw [← hY, ← lift_eval] at hz
  let T := (1 : Q) ⊗ₖ A
  have he : Tᴴ * T = d • T := by
    unfold T
    rw [conjTranspose_kronecker, conjTranspose_one, ha, ← mul_kronecker_mul, one_mul, hi,
      kronecker_smul]
  have hnz : (T * lift Y) *ᵥ z = 0 := by
    apply (conjTranspose_mul_self_mulVec_eq_zero _ _).mp
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ, he,
      Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, smul_mulVec, hz, smul_zero]
  intro t x
  let u : B → ℂ := fun j => ∑ l, A x (j,l) * z l
  have hy : Y *ᵥ u = 0 := by
    funext k
    have f := congrFun hnz (k,x)
    rw [← mulVec_mulVec] at f
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, T, lift, of_apply, kronecker_apply,
      Matrix.one_apply, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, if_true,
      Pi.zero_apply] at f
    simp only [mulVec, dotProduct, u, Finset.mul_sum, Pi.zero_apply]
    convert f using 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hdet : b.adjugate.det ≠ 0 := by rw [det_adjugate]; exact pow_ne_zero _ hn
  have hinj : Function.Injective b.adjugate.mulVec :=
    mulVec_injective_iff_isUnit.mpr (b.adjugate.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))
  have hu : u = 0 := by
    apply hinj
    rw [← hY, ← mulVec_mulVec, hy, mulVec_zero, mulVec_zero]
  exact congrFun hu t

/-- Local spectra agree and are nonsingular. Every pair has at least four
simultaneously saturated directions in the remaining five qubits. -/
theorem saturation {P : CodeOp} (hp : Pᴴ = P) (hi : P * P = P) (hr : P.rank = 25)
    (hd : detects P) :
    ∃ a : S → Q,
      (∀ i, Marginal P i (a i) ∧ (a i).trace = 1 ∧ (a i).PosDef) ∧
      (∀ i j, (a i).charpoly = (a j).charpoly) ∧
      ∀ i j, i ≠ j → ∃ e : GridMap, Good i e ∧ Good j (turn.trans e) ∧
        ∃ Z : Submodule ℂ (D → ℂ), 4 ≤ Module.finrank ℂ Z ∧
        ∀ z ∈ Z, Saturates (gap (flatten e P) P (a i)) z ∧
          Saturates (gap (flatten (turn.trans e) P) P (a j)) z := by
  obtain ⟨a,h,he,hw⟩ := uniform hp hi hr hd
  have ht : P.trace = 25 := by rw [trace_rank P hi,hr]; norm_num
  have d (i j : S) : (a i).det = (a j).det := by
    rw [det_eq_sign_charpoly_coeff, det_eq_sign_charpoly_coeff, he i j]
  have ns := marginal_nonsingular hp hr (fun i => (h i).1) (fun i => (h i).2.1) d
  refine ⟨a, fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.posDef_iff_det_ne_zero.mpr (ns i)⟩, he, ?_⟩
  intro i j hij
  obtain ⟨e,ei,ej,H,_,_,hdim,h1,h2⟩ := hw i j hij
  refine ⟨e,ei,ej,LinearMap.ker H.mulVecLin,hdim,?_⟩
  intro z hz
  change H *ᵥ z = 0 at hz
  obtain ⟨g1,g2,_⟩ := gap_id _ _ _ hp hi ht (h i).2.2 (gram hp (h i).1 ei)
  obtain ⟨k1,k2,_⟩ := gap_id _ _ _ hp hi ht (h j).2.2 (gram hp (h j).1 ej)
  exact ⟨uncontract (h j).2.2 (ns j) g1 g2 (by rw [h1,hz]),
    uncontract (h i).2.2 (ns i) k1 k2 (by rw [h2,hz])⟩

end SevenPair
end

#print axioms SevenPair.uniform
#print axioms SevenPair.saturation
