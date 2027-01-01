import OMAStatements.S_maximum_seven_qubit_distance_two_code

-- SPDX-License-Identifier: Apache-2.0
/-!
# Extra detection between any pair of sites implies dimension at most 16

Definitions: https://github.com/lefttosolve2/open-math-agents/blob/efd159a31be867ac39d9dc16d1c0c4b326e59832/statements/maximum-seven-qubit-distance-two-code.lean

The trace argument follows H3 by @huurou in open-math-agents.
Neither the imported proposition main nor any nonstandard axiom is used.
This proves necessary conditions, leaving the dimension-25 case open.
-/
open Matrix
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair

abbrev S := Fin 7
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

end SevenPair
end

open Matrix OMA.S_maximum_seven_qubit_distance_two_code
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair

theorem site_add (i : S) (A B : Q) :
    atSite i (A + B) = atSite i A + atSite i B := by
  ext x y
  simp only [atSite, of_apply, Matrix.add_apply]
  split <;> simp

theorem site_sub (i : S) (A B : Q) :
    atSite i (A - B) = atSite i A - atSite i B := by
  ext x y
  simp only [atSite, of_apply, Matrix.sub_apply]
  split <;> simp

theorem site_smul (i : S) (c : ℂ) (A : Q) :
    atSite i (c • A) = c • atSite i A := by
  ext x y
  by_cases h : ∀ k : Fin 7, k ≠ i → x k = y k <;> simp [atSite,h]

theorem site_star (i : S) (A : Q) : (atSite i A)ᴴ = atSite i Aᴴ := by
  ext x y
  have h : (∀ k : Fin 7, k ≠ i → y k = x k) ↔ ∀ k : Fin 7, k ≠ i → x k = y k :=
    ⟨fun f k u => (f k u).symm, fun f k u => (f k u).symm⟩
  simp [atSite,h]
  split <;> simp_all

theorem site_act (i : S) (A : Q) (M : CodeOp) (x y : Bits) :
    (atSite i A * M) x y = ∑ t : B, A (x i) t * M (Function.update x i t) y := by
  classical
  rw [Matrix.mul_apply]
  let F := fun z : Bits => ∀ k, k ≠ i → x k = z k
  have ht (z : Bits) (h : F z) : Function.update x i (z i) = z := by
    funext k
    by_cases hk : k = i
    · simp [hk]
    · simpa [hk] using h k hk
  have hu (t : B) : F (Function.update x i t) := fun k hk => by simp [hk]
  simp only [atSite, of_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun z _ => z i) (fun t _ => Function.update x i t)
    (fun _ _ => Finset.mem_univ _) (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu t⟩)
    (fun z hz => ht z (Finset.mem_filter.mp hz).2) (fun t _ => by simp) ?_
  intro z hz
  rw [ht z (Finset.mem_filter.mp hz).2]

theorem site_mul (i : S) (A C : Q) :
    atSite i A * atSite i C = atSite i (A * C) := by
  ext x y
  have h (t : B) : (∀ k, k ≠ i → Function.update x i t k = y k) ↔
      ∀ k, k ≠ i → x k = y k := by
    constructor <;> intro ht k hk <;> simpa [hk] using ht k hk
  rw [site_act]
  by_cases e : ∀ k : Fin 7, k ≠ i → x k = y k <;>
    simp [atSite,h,e,Matrix.mul_apply]

theorem site_comm {i j : S} (h : i ≠ j) (A C : Q) :
    atSite i A * atSite j C = atSite j C * atSite i A := by
  have step (M : CodeOp) (x y : Bits) :
      (atSite i A * (atSite j C * M)) x y = (atSite j C * (atSite i A * M)) x y := by
    simp only [site_act, Function.update_of_ne h, Function.update_of_ne h.symm,
      Function.update_comm h, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  ext x y
  simpa using step 1 x y

theorem cell_mul (r s t : B) : cell r s * cell s t = cell r t := by
  ext x y
  by_cases h : x = r <;> by_cases g : y = t <;>
    simp [Matrix.mul_apply,cell,h,g]

theorem cell_star (r s : B) : (cell r s)ᴴ = cell s r := by
  ext x y
  simp [cell,and_comm]

theorem cell_one : cell 0 0 + cell 1 1 = (1 : Q) := by
  ext x y
  fin_cases x <;> fin_cases y <;> norm_num [cell, Matrix.one_apply]

theorem cell_trace (r : B) : (cell r r).trace = 1 := by
  simp [trace,cell]

end SevenPair
end

open Matrix OMA.S_maximum_seven_qubit_distance_two_code
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair

def FreeAt (F : CodeOp) (i : S) : Prop := ∀ A, atSite i A * F = F * atSite i A

theorem free_site {i j : S} (h : i ≠ j) (A : Q) : FreeAt (atSite i A) j :=
  fun B => site_comm h.symm B A

theorem FreeAt.mul {F G : CodeOp} {i : S} (f : FreeAt F i) (g : FreeAt G i) :
    FreeAt (F * G) i := fun A => by rw [← Matrix.mul_assoc, f, Matrix.mul_assoc, g, Matrix.mul_assoc]

theorem FreeAt.add {F G : CodeOp} {i : S} (f : FreeAt F i) (g : FreeAt G i) :
    FreeAt (F + G) i := fun A => by rw [Matrix.mul_add, Matrix.add_mul, f, g]

theorem cell_select (A : Q) (t : B) :
    cell 0 t * A * cell t 0 = A t t • cell 0 0 := by
  ext x y
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [Matrix.mul_apply, cell, hx, hy]

theorem trace_step {F : CodeOp} {i : S} (hf : FreeAt F i) (A : Q) :
    (F * atSite i A).trace = A.trace * (F * atSite i (cell 0 0)).trace := by
  have item (t : B) : (F * atSite i A * atSite i (cell t t)).trace =
      A t t * (F * atSite i (cell 0 0)).trace := by
    rw [← cell_mul t 0 t, ← site_mul, ← Matrix.mul_assoc, trace_mul_cycle,
        ← Matrix.mul_assoc, hf, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc
          (atSite i (cell 0 t)), site_mul, site_mul, cell_select, site_smul, Matrix.mul_smul,
        trace_smul, smul_eq_mul]
  have split : atSite i (cell 0 0) + atSite i (cell 1 1) = 1 := by
    rw [← site_add, cell_one, at_one]
  have e := congrArg (fun Z => (F * atSite i A * Z).trace) split
  simp only [Matrix.mul_add, trace_add, item, Matrix.mul_one] at e
  rw [← e, ← add_mul]
  simp [trace,Fin.sum_univ_two]

theorem trace_free {F : CodeOp} {i : S} (hf : FreeAt F i) (A : Q) :
    (F * atSite i A).trace = F.trace / 2 * A.trace := by
  have t := trace_step hf 1
  rw [at_one, Matrix.mul_one, trace_one] at t
  norm_num [B, QubitOp] at t
  rw [trace_step hf A,t]
  ring

theorem trace_site (i : S) (A : Q) : (atSite i A).trace = 64 * A.trace := by
  have f : FreeAt 1 i := fun Z => by rw [Matrix.mul_one, Matrix.one_mul]
  have u := trace_free f A
  rw [Matrix.one_mul, trace_one] at u
  norm_num [Bits,Fintype.card_fun] at u
  exact u

theorem rank_of_trace {F : CodeOp} (h : F * F = F) {n : ℕ} (t : F.trace = n) :
    F.rank = n := by
  rw [trace_rank _ h] at t
  exact_mod_cast t

end SevenPair
end

open Matrix OMA.S_maximum_seven_qubit_distance_two_code
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair

def strip (i : S) (M : CodeOp) (t : B) := atSite i (cell 0 t) * M

def strips (i : S) (M : CodeOp) : Matrix Bits (B × Bits) ℂ :=
  Matrix.of fun x w => strip i M w.1 x w.2

def Cross (M P : CodeOp) (i : S) (a : Q) : Prop :=
  ∀ r s, Mᴴ * atSite i (cell r s) * M = a r s • P

theorem strip_mul {M P : CodeOp} {i : S} {a : Q} (hc : Cross M P i a) (r s : B) :
    (strip i M r)ᴴ * strip i M s = a r s • P := by
  unfold strip
  rw [conjTranspose_mul, site_star, cell_star, ← Matrix.mul_assoc, Matrix.mul_assoc Mᴴ,
    site_mul,cell_mul,hc]

theorem strips_gram {M P : CodeOp} {i : S} {a : Q} (hc : Cross M P i a) :
    (strips i M)ᴴ * strips i M = a ⊗ₖ P := by
  ext ⟨r,x⟩ ⟨s,y⟩
  exact congrFun (congrFun (strip_mul hc r s) x) y

theorem two_rank (P : CodeOp) (hi : P * P = P) :
    ((1 : Q) ⊗ₖ P).rank = 2 * P.rank := by
  have h : ((1 : Q) ⊗ₖ P) * (1 ⊗ₖ P) = 1 ⊗ₖ P := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hi]
  have t := trace_rank _ h
  rw [trace_kronecker,trace_one,trace_rank _ hi] at t
  norm_num [B] at t
  exact_mod_cast t.symm

theorem singular_if_small {M P : CodeOp} {i : S} {a : Q} (hi : P * P = P)
    (hc : Cross M P i a) (hu : (strips i M).rank < 2 * P.rank) : a.det = 0 := by
  by_contra h
  have prod : (a ⊗ₖ P) * (a⁻¹ ⊗ₖ P) = 1 ⊗ₖ P := by
    rw [← mul_kronecker_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), hi]
  have b := rank_mul_le_left (a ⊗ₖ P) (a⁻¹ ⊗ₖ P)
  rw [prod, two_rank _ hi, ← strips_gram hc] at b
  exact (not_le.mpr hu) (b.trans (rank_mul_le_right _ _))

end SevenPair
end

open Matrix OMA.S_maximum_seven_qubit_distance_two_code
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair

theorem dep_zero {M P : CodeOp} {i : S} {a : Q} (hc : Cross M P i a)
    {v : B → ℂ} (hv : a *ᵥ v = 0) :
    v 0 • strip i M 0 + v 1 • strip i M 1 = 0 := by
  let N := v 0 • strip i M 0 + v 1 • strip i M 1
  have h (r : B) : (strip i M r)ᴴ * N = 0 := by
    have e : v 0 * a r 0 + v 1 * a r 1 = 0 := by
      simpa [mulVec,dotProduct,Fin.sum_univ_two, mul_comm] using congrFun hv r
    unfold N
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, strip_mul hc, strip_mul hc,
      smul_smul, smul_smul, ← add_smul, e, zero_smul]
  change N = 0
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  conv_lhs => lhs; unfold N
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, h, h, smul_zero, smul_zero, add_zero]

def dep_matrix (v : B → ℂ) (t : B) : Q :=
  (v t)⁻¹ • (v 0 • cell t 0 + v 1 • cell t 1)

theorem dep_trace (v : B → ℂ) (t : B) (ht : v t ≠ 0) :
    (dep_matrix v t).trace = 1 := by
  fin_cases t <;>
    simp [trace,dep_matrix,Fin.sum_univ_two,cell] at ht ⊢ <;> exact inv_mul_cancel₀ ht

theorem dep_sq (v : B → ℂ) (t : B) (ht : v t ≠ 0) :
    dep_matrix v t * dep_matrix v t = dep_matrix v t := by
  ext a b
  fin_cases a <;> fin_cases b <;> fin_cases t <;>
    simp [dep_matrix,Matrix.mul_apply,cell] at ht ⊢ <;>
    field_simp

theorem dep_kills {i : S} {M : CodeOp} {v : B → ℂ}
    (h : v 0 • strip i M 0 + v 1 • strip i M 1 = 0) (t : B) :
    atSite i (dep_matrix v t) * M = 0 := by
  have f := congrArg (fun Z => atSite i (cell t 0) * Z) h
  simp only [strip, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, site_mul,
    cell_mul, Matrix.mul_zero] at f
  rw [dep_matrix,site_smul,site_add,site_smul,site_smul,Matrix.smul_mul,
    Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,f,smul_zero]

theorem support_line {M P : CodeOp} {i : S} {a : Q} (hc : Cross M P i a)
    (hs : a.det = 0) : ∃ C : Q, C * C = C ∧ C.trace = 1 ∧ atSite i C * M = M := by
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  obtain ⟨t,ht⟩ := Function.ne_iff.mp hv
  change v t ≠ 0 at ht
  refine ⟨1 - dep_matrix v t, ?_, ?_, ?_⟩
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, dep_sq v t ht,
        sub_self, sub_zero]
  · rw [trace_sub, trace_one, dep_trace v t ht]
    norm_num [B]
  · rw [site_sub, at_one, Matrix.sub_mul, Matrix.one_mul, dep_kills (dep_zero hc h), sub_zero]

end SevenPair
end

open Matrix OMA.S_maximum_seven_qubit_distance_two_code
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair

theorem free_sq {F : CodeOp} {i : S} {C : Q} (f : FreeAt F i) (h : F * F = F)
    (hc : C * C = C) :
    F * atSite i C * (F * atSite i C) = F * atSite i C := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc F, f, ← Matrix.mul_assoc, h,
    Matrix.mul_assoc, site_mul,hc]

theorem strip_rank_le {M F : CodeOp} {i : S} (hf : F * F = F) (hm : F * M = M)
    (f : FreeAt F i) {n : ℕ} (ht : F.trace = 2 * n) :
    (strips i M).rank ≤ n := by
  let H := F * atSite i (cell 0 0)
  have hh : H * H = H := free_sq f hf (cell_mul 0 0 0)
  have ht' : H.trace = (n : ℂ) := by
    unfold H
    rw [trace_free f, cell_trace, ht]
    ring
  have hs (t : B) : H * strip i M t = strip i M t := by
    unfold H strip
    rw [← Matrix.mul_assoc, Matrix.mul_assoc F, site_mul,cell_mul,← f,Matrix.mul_assoc,hm]
  have hu : H * strips i M = strips i M := by
    ext x ⟨t,y⟩
    exact congrFun (congrFun (hs t) x) y
  have hv := rank_mul_le_left H (strips i M)
  rwa [hu,rank_of_trace hh ht'] at hv

theorem line_support_rank {L C D : Q} {i j : S} (hij : i ≠ j)
    (hl : L * L = L) (ht : L.trace = 1)
    (hc : C * C = C) (hc' : C.trace = 1) (hd : D * D = D) (hd' : D.trace = 1) :
    let F := atSite i L * atSite j C + atSite i (1-L) * atSite j D
    F * F = F ∧ F.trace = 64 ∧ ∀ k, i ≠ k → j ≠ k → FreeAt F k := by
  have hs : (1-L) * (1-L) = 1-L := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hl, sub_self, sub_zero]
  have he : (1-L).trace = 1 := by rw [trace_sub,trace_one,ht]; norm_num [B]
  have h1 : atSite i L * atSite i L = atSite i L := by rw [site_mul, hl]
  have h2 : atSite i (1-L) * atSite i (1-L) = atSite i (1-L) := by rw [site_mul, hs]
  have hz : atSite i (1-L) = 1 - atSite i L := by rw [site_sub, at_one]
  have h3 : atSite i L * atSite j C * (atSite i (1-L) * atSite j D) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (atSite i L), site_comm hij.symm,
      ← Matrix.mul_assoc,hz,Matrix.mul_sub,Matrix.mul_one,h1,sub_self,Matrix.zero_mul,
      Matrix.zero_mul]
  have h4 : atSite i (1-L) * atSite j D * (atSite i L * atSite j C) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (atSite i (1-L)), site_comm hij.symm,
      ← Matrix.mul_assoc,hz,Matrix.sub_mul,Matrix.one_mul,h1,sub_self,Matrix.zero_mul,
      Matrix.zero_mul]
  dsimp only
  refine ⟨?_, ?_, fun k ha hb =>
    ((free_site ha _).mul (free_site hb _)).add ((free_site ha _).mul (free_site hb _))⟩
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h3, h4, add_zero, zero_add,
      free_sq (free_site hij _) h1 hc, free_sq (free_site hij _) h2 hd]
  · rw [trace_add,trace_free (free_site hij _),trace_free (free_site hij _),
      trace_site,trace_site,ht,he,hc',hd']
    norm_num

end SevenPair
end

open Matrix OMA.S_maximum_seven_qubit_distance_two_code
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair

theorem fourth_site (i j k : S) : ∃ l, i ≠ l ∧ j ≠ l ∧ k ≠ l := by
  have h : ({i,j,k} : Finset S).card < (Finset.univ : Finset S).card := by
    have g := Finset.card_insert_le i ({j,k} : Finset S)
    have f := Finset.card_insert_le j ({k} : Finset S)
    rw [Finset.card_singleton] at f
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨l,_,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hl
  exact ⟨l,Ne.symm hl.1,Ne.symm hl.2.1,Ne.symm hl.2.2⟩

theorem strip_support {P M F : CodeOp} {i : S} {a : Q} {n : ℕ}
    (hi : P * P = P) (hr : n < 2 * P.rank) (hc : Cross M P i a)
    (hf : F * F = F) (ht : F.trace = 2 * n) (hm : F * M = M) (f : FreeAt F i) :
    ∃ C : Q, C * C = C ∧ C.trace = 1 ∧ atSite i C * M = M :=
  support_line hc (singular_if_small hi hc ((strip_rank_le hf hm f ht).trans_lt hr))

theorem support_bound {P F : CodeOp} (hp : Pᴴ = P) (hi : P * P = P) (hd : detects P)
    (hf : F * F = F) (ht : F.trace = 64) (hm : F * P = P)
    {k l : S} (hkl : k ≠ l) (fk : FreeAt F k) (fl : FreeAt F l) :
    P.rank ≤ 16 := by
  by_contra! hr
  have hx (r : S) : ∃ a, Cross P P r a := by
    obtain ⟨a,h,_⟩ := make_marginal hi hd r
    exact ⟨a, fun x y => by rw [hp, h]⟩
  obtain ⟨a,ha⟩ := hx k
  obtain ⟨b,hb⟩ := hx l
  obtain ⟨C,hc,tc,uc⟩ := strip_support (n := 32) hi (by omega) ha hf
    (by rw [ht]; norm_num) hm fk
  let J := F * atSite k C
  have hj : J * J = J := free_sq fk hf hc
  have tj : J.trace = 32 := by
    unfold J
    rw [trace_free fk, ht, tc]
    norm_num
  have fj : FreeAt J l := fl.mul (free_site hkl C)
  have uj : J * P = P := by unfold J; rw [Matrix.mul_assoc,uc,hm]
  obtain ⟨D,hD,tD,uD⟩ := strip_support (n := 16) hi (by omega) hb hj
    (by rw [tj]; norm_num) uj fj
  have r : (J * atSite l D).rank = 16 :=
    rank_of_trace (free_sq fj hj hD) (by rw [trace_free fj,tj,tD]; norm_num)
  have w := Matrix.rank_mul_le_left (J * atSite l D) P
  rw [r, Matrix.mul_assoc, uD, uj] at w
  omega

theorem cross_project {i j : S} (hij : i ≠ j) {L a : Q} (hs : Lᴴ = L) (hl : L * L = L)
    {P : CodeOp} (hp : Pᴴ = P)
    (h : ∀ r s, P * atSite i L * atSite j (cell r s) * P = a r s • P) :
    Cross (atSite i L * P) P j a := by
  intro r s
  rw [conjTranspose_mul, hp, site_star, hs, ← Matrix.mul_assoc, Matrix.mul_assoc (P * atSite i L),
    site_comm hij.symm, ← Matrix.mul_assoc, Matrix.mul_assoc P, site_mul, hl, h]

theorem project_support {i j : S} (hij : i ≠ j) {L a : Q} (hs : Lᴴ = L)
    (hl : L * L = L) (ht : L.trace = 1) {P : CodeOp}
    (hp : Pᴴ = P) (hi : P * P = P) (hr : 16 < P.rank)
    (h : ∀ r s, P * atSite i L * atSite j (cell r s) * P = a r s • P) :
    ∃ C : Q, C * C = C ∧ C.trace = 1 ∧ atSite j C * (atSite i L * P) = atSite i L * P := by
  apply strip_support (F := atSite i L) (n := 32) hi (by omega) (cross_project hij hs hl hp h)
  · rw [site_mul,hl]
  · rw [trace_site,ht]
    norm_num
  · rw [← Matrix.mul_assoc,site_mul,hl]
  · exact free_site hij L

end SevenPair
end

open Matrix OMA.S_maximum_seven_qubit_distance_two_code
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair

/-- A code which also detects every product of a fixed rank-one projection
at i with a matrix unit at j can have dimension at most 16. -/
theorem extra_bound {P : CodeOp} (hp : Pᴴ = P) (hi : P * P = P) (hd : detects P)
    {i j : S} (hij : i ≠ j) {L : Q} (hs : Lᴴ = L) (hl : L * L = L) (ht : L.trace = 1)
    (ha : ∀ r s, ∃ c : ℂ, P * atSite i L * atSite j (cell r s) * P = c • P) :
    P.rank ≤ 16 := by
  by_contra! hr
  choose A h using ha
  obtain ⟨C,hc,tc,uc⟩ := project_support (a := Matrix.of A) hij hs hl ht hp hi hr h
  obtain ⟨b,hb,_⟩ := make_marginal hi hd j
  have e (r s : B) : P * atSite i (1-L) * atSite j (cell r s) * P =
      (b - Matrix.of A) r s • P := by
    rw [site_sub, at_one,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.sub_mul,
      h, hb,Matrix.sub_apply,of_apply,sub_smul]
  have hs' : (1-L)ᴴ = 1-L := by rw [conjTranspose_sub,conjTranspose_one,hs]
  have hl' : (1-L) * (1-L) = 1-L := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,hl,sub_self,sub_zero]
  have ht' : (1-L).trace = 1 := by rw [trace_sub,trace_one,ht]; norm_num [B]
  obtain ⟨D,hD,tD,uD⟩ := project_support hij hs' hl' ht' hp hi hr e
  obtain ⟨k,hik,hjk,_⟩ := fourth_site i j i
  obtain ⟨l,hil,hjl,hkl⟩ := fourth_site i j k
  have facts := line_support_rank hij hl ht hc tc hD tD
  have hfp : (atSite i L * atSite j C + atSite i (1-L) * atSite j D) * P = P := by
    rw [Matrix.add_mul, site_comm hij L C, site_comm hij (1-L) D,
      Matrix.mul_assoc, Matrix.mul_assoc (atSite j D), uc, uD, ← Matrix.add_mul,
      ← site_add, show L + (1-L) = 1 by abel, at_one, Matrix.one_mul]
  exact (not_le.mpr hr) (support_bound hp hi hd facts.1 facts.2.1 hfp hkl
    (facts.2.2 k hik hjk) (facts.2.2 l hil hjl))

theorem some_correlation {P : CodeOp} (hp : Pᴴ = P) (hi : P * P = P)
    (hd : detects P) (hr : 16 < P.rank)
    {i j : S} (hij : i ≠ j) {L : Q} (hs : Lᴴ = L) (hl : L * L = L) (ht : L.trace = 1) :
    ∃ r s : B, ∀ c : ℂ, P * atSite i L * atSite j (cell r s) * P ≠ c • P := by
  by_contra! h
  exact (not_le.mpr hr) (extra_bound hp hi hd hij hs hl ht h)

end SevenPair
end

open Matrix OMA.S_maximum_seven_qubit_distance_two_code
open scoped Matrix Kronecker ComplexOrder MatrixOrder
noncomputable section
namespace SevenPair

def Single (A : Q) : Prop := A = pauliX ∨ A = pauliY ∨ A = pauliZ

theorem cell_basis (r s : B) : ∃ p q u v : ℂ,
    cell r s = p • (1 : Q) + q • pauliX + u • pauliY + v • pauliZ := by
  fin_cases r <;> fin_cases s
  · refine ⟨1/2,0,0,1/2,?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [cell,pauliZ,Matrix.one_apply]
  · refine ⟨0,1/2,Complex.I/2,0,?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [cell,pauliX,pauliY,div_mul_eq_mul_div, Complex.I_mul_I]
  · refine ⟨0,1/2,-Complex.I/2,0,?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [cell,pauliX,pauliY,div_mul_eq_mul_div, Complex.I_mul_I]
  · refine ⟨1/2,0,0,-1/2,?_⟩
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [cell,pauliZ,Matrix.one_apply]

/-- Each nondegenerate binary observable at i has a non-scalar two-site
compression against at least one Pauli at every other site j. -/
theorem axis_correlation {P : CodeOp} (hp : Pᴴ = P) (hi : P * P = P) (hd : detects P)
    (hr : 16 < P.rank) {i j : S} (hij : i ≠ j)
    {A : Q} (hs : Aᴴ = A) (ha : A * A = 1) (ht : A.trace = 0)
    (hA : ∃ a : ℂ, P * atSite i A * P = a • P) :
    ∃ T : Q, Single T ∧ ∀ c : ℂ, P * atSite i A * atSite j T * P ≠ c • P := by
  by_contra! h
  obtain ⟨a,ea⟩ := hA
  obtain ⟨x,ex⟩ := h pauliX (.inl rfl)
  obtain ⟨y,ey⟩ := h pauliY (.inr (.inl rfl))
  obtain ⟨z,ez⟩ := h pauliZ (.inr (.inr rfl))
  obtain ⟨b,hb,_⟩ := make_marginal hi hd j
  let L := (1/2 : ℂ) • (1+A)
  have sl : Lᴴ = L := by
    unfold L
    rw [conjTranspose_smul,conjTranspose_add,conjTranspose_one,hs]
    norm_num
  have il : L * L = L := by
    unfold L
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
      Matrix.mul_one,ha]
    module
  have tl : L.trace = 1 := by
    unfold L
    rw [trace_smul, trace_add, trace_one, ht]
    norm_num [B]
  apply (not_le.mpr hr) (extra_bound hp hi hd hij sl il tl ?_)
  intro r s
  obtain ⟨p,q,u,v,hc⟩ := cell_basis r s
  have e : P * atSite i A * atSite j (cell r s) * P =
      (p*a + q*x + u*y + v*z) • P := by
    rw [hc,combo]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,ea,ex,ey,ez,smul_smul,add_smul]
  refine ⟨(1/2) * (b r s + (p*a + q*x + u*y + v*z)),?_⟩
  unfold L
  rw [site_smul,site_add,at_one,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.add_mul,Matrix.add_mul,e,hb,← add_smul, smul_smul]

theorem pauli_correlation {P : CodeOp} (hp : Pᴴ = P) (hi : P * P = P) (hd : detects P)
    (hr : 16 < P.rank) {i j : S} (hij : i ≠ j) {A : Q} (h : Single A) :
    ∃ T : Q, Single T ∧ ∀ c : ℂ, P * atSite i A * atSite j T * P ≠ c • P := by
  apply axis_correlation hp hi hd hr hij _ _ _ (hd i A h)
  · rcases h with h|h|h <;> rw [h] <;> ext x y <;>
      fin_cases x <;> fin_cases y <;> norm_num [pauliX,pauliY,pauliZ]
  · rcases h with h|h|h <;> rw [h] <;> ext x y <;>
      fin_cases x <;> fin_cases y <;>
      norm_num [pauliX,pauliY,pauliZ,Matrix.one_apply,Matrix.mul_apply,Fin.sum_univ_two]
  · rcases h with h|h|h <;> rw [h] <;> norm_num [pauliX,pauliY,pauliZ,trace,Fin.sum_univ_two]

end SevenPair
end
#print axioms SevenPair.extra_bound
#print axioms SevenPair.some_correlation
#print axioms SevenPair.axis_correlation
#print axioms SevenPair.pauli_correlation
