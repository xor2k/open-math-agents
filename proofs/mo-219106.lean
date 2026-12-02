import OMAStatements.S_mo_219106

open scoped BigOperators Matrix Kronecker
open Matrix

namespace OMA.Mo219106

/-!
A block boost with a normalized Hadamard matrix preserves the split form.
Its small entries bound the mixed term for short integral vectors, while
orthogonality bounds it for all vectors. The two halves of a null vector
have equal squared lengths, so a strict lower bound of two on each suffices.
-/

private noncomputable def hadamardFour : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/2, 1/2, 1/2, 1/2;
     1/2, -1/2, 1/2, -1/2;
     1/2, 1/2, -1/2, -1/2;
     1/2, -1/2, -1/2, 1/2]

private lemma hadamardFour_orthogonal : hadamardFour * hadamardFourᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hadamardFour, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private lemma hadamardFour_abs (i j : Fin 4) : |hadamardFour i j| = 1 / 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [hadamardFour]

-- Adapted from `hexI_double` in proofs/Hadamard.HadamardConjecture.variants.first_cases.lean.
private lemma orthogonal_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : A * Aᵀ = 1) (hB : B * Bᵀ = 1) :
    (A ⊗ₖ B) * (A ⊗ₖ B)ᵀ = 1 := by
  rw [show (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ from (Matrix.kroneckerMap_transpose _ _ _).symm,
    ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

private noncomputable def hadamardSixteen := hadamardFour ⊗ₖ hadamardFour

private def indexEquiv : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) ≃ Fin 256 :=
  (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

private noncomputable def flatOrthogonal : Matrix (Fin 256) (Fin 256) ℝ :=
  (hadamardSixteen ⊗ₖ hadamardSixteen).submatrix indexEquiv.symm indexEquiv.symm

private lemma flatOrthogonal_mul_transpose : flatOrthogonal * flatOrthogonalᵀ = 1 := by
  have h : hadamardSixteen * hadamardSixteenᵀ = 1 :=
    orthogonal_kronecker hadamardFour_orthogonal hadamardFour_orthogonal
  rw [flatOrthogonal, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    orthogonal_kronecker h h, Matrix.submatrix_one_equiv]

private lemma flatOrthogonal_abs (i j : Fin 256) : |flatOrthogonal i j| = 1 / 16 := by
  norm_num [flatOrthogonal, hadamardSixteen, abs_mul, hadamardFour_abs]

private noncomputable def boost {ι : Type*} [DecidableEq ι] (O : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks ((5 / 4 : ℝ) • 1) ((3 / 4 : ℝ) • O)
    ((3 / 4 : ℝ) • Oᵀ) ((5 / 4 : ℝ) • 1)

private lemma boost_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix ι ι ℝ) (hO : Oᵀ * O = 1) : (boost O).det = 1 := by
  let A : Matrix ι ι ℝ := (5 / 4 : ℝ) • 1
  let B : Matrix ι ι ℝ := (4 / 5 : ℝ) • 1
  have hAB : A * B = 1 := by
    norm_num [A, B, smul_smul]
  let _ : Invertible A := ⟨B, mul_eq_one_symm hAB, hAB⟩
  change (Matrix.fromBlocks A ((3 / 4 : ℝ) • O) ((3 / 4 : ℝ) • Oᵀ) A).det = 1
  rw [Matrix.det_fromBlocks₁₁, invOf_eq_right_inv hAB]
  have hSchur : A - ((3 / 4 : ℝ) • Oᵀ) * B * ((3 / 4 : ℝ) • O) = B := by
    simp only [A, B, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, hO,
      ← sub_smul]
    congr 1
    norm_num
  rw [hSchur]
  simp only [A, B, Matrix.det_smul, Matrix.det_one, mul_one, ← mul_pow]
  norm_num

private noncomputable def squaredLength {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, v i ^ 2

private lemma squaredLength_eq_dot {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    squaredLength v = v ⬝ᵥ v := by
  simp [squaredLength, dotProduct, pow_two]

private lemma squaredLength_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix ι ι ℝ) (hO : Oᵀ * O = 1) (v : ι → ℝ) :
    squaredLength (O *ᵥ v) = squaredLength v := by
  rw [squaredLength_eq_dot, squaredLength_eq_dot,
    ← Matrix.dotProduct_transpose_mulVec (A := O) (x := v) (y := O *ᵥ v),
    Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]

private lemma squaredLength_linear {ι : Type*} [Fintype ι] (a b : ι → ℝ) (c s : ℝ) :
    squaredLength (fun i => c * a i + s * b i) =
      c ^ 2 * squaredLength a + s ^ 2 * squaredLength b + (2 * c * s) * (a ⬝ᵥ b) := by
  simp only [squaredLength, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma boost_squaredLengths {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix ι ι ℝ) (hO : Oᵀ * O = 1) (hOt : O * Oᵀ = 1)
    (a b : ι → ℝ) :
    squaredLength ((boost O *ᵥ Sum.elim a b) ∘ Sum.inl) =
        (25 / 16) * squaredLength a + (9 / 16) * squaredLength b + (15 / 8) * (a ⬝ᵥ (O *ᵥ b)) ∧
    squaredLength ((boost O *ᵥ Sum.elim a b) ∘ Sum.inr) =
        (25 / 16) * squaredLength b + (9 / 16) * squaredLength a + (15 / 8) * (a ⬝ᵥ (O *ᵥ b)) := by
  have ht : Oᵀᵀ * Oᵀ = 1 := by simpa only [Matrix.transpose_transpose] using hOt
  have hcoords : boost O *ᵥ Sum.elim a b =
      Sum.elim (fun i => (5 / 4) * a i + (3 / 4) * (O *ᵥ b) i)
        (fun i => (5 / 4) * b i + (3 / 4) * (Oᵀ *ᵥ a) i) := by
    rw [boost, Matrix.fromBlocks_mulVec]
    have ha : Sum.elim a b ∘ Sum.inl = a := rfl
    have hb : Sum.elim a b ∘ Sum.inr = b := rfl
    rw [ha, hb]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
    funext i
    cases i <;> simp [add_comm]
  rw [hcoords]
  change squaredLength (fun i => (5 / 4) * a i + (3 / 4) * (O *ᵥ b) i) = _ ∧
    squaredLength (fun i => (5 / 4) * b i + (3 / 4) * (Oᵀ *ᵥ a) i) = _
  rw [squaredLength_linear, squaredLength_linear, squaredLength_mulVec O hO,
    squaredLength_mulVec Oᵀ ht, Matrix.dotProduct_transpose_mulVec]
  norm_num

private lemma boost_preserves_splitForm {n : ℕ}
    (O : Matrix (Fin n) (Fin n) ℝ) (hO : Oᵀ * O = 1) (hOt : O * Oᵀ = 1)
    (x : (Fin n ⊕ Fin n) → ℝ) :
    OMA.S_mo_219106.splitForm (boost O *ᵥ x) = OMA.S_mo_219106.splitForm x := by
  let a := x ∘ Sum.inl
  let b := x ∘ Sum.inr
  have h := boost_squaredLengths O hO hOt a b
  rw [Sum.elim_comp_inl_inr x] at h
  change squaredLength ((boost O *ᵥ x) ∘ Sum.inl) -
      squaredLength ((boost O *ᵥ x) ∘ Sum.inr) = squaredLength a - squaredLength b
  rw [h.1, h.2]
  ring

private lemma squaredLength_int_one_le {ι : Type*} [Fintype ι]
    (z : ι → ℤ) (i : ι) (hi : z i ≠ 0) : 1 ≤ squaredLength (fun j => (z j : ℝ)) := by
  have h : 1 ≤ |(z i : ℝ)| := by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs hi
  exact ((one_le_sq_iff_one_le_abs _).2 h).trans
    (Finset.single_le_sum (f := fun j => (z j : ℝ) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i))

private lemma sum_abs_int_le_squaredLength {ι : Type*} [Fintype ι] (z : ι → ℤ) :
    (∑ i, |(z i : ℝ)|) ≤ squaredLength (fun i => (z i : ℝ)) := by
  apply Finset.sum_le_sum
  intro i _
  rw [← Int.cast_abs, ← Int.cast_pow, Int.cast_le, Int.abs_eq_natAbs]
  exact Int.natAbs_le_self_sq (z i)

private lemma flat_cross_lower_bound (a b : Fin 256 → ℝ) :
    -(1 / 16 * (∑ i, |a i|) * (∑ j, |b j|)) ≤ a ⬝ᵥ (flatOrthogonal *ᵥ b) := by
  rw [Matrix.dot_mulVec_eq_sum_sum]
  calc
    _ = ∑ j, ∑ i, -(1 / 16 * |b j| * |a i|) := by
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      simpa only [abs_mul, flatOrthogonal_abs, mul_comm, mul_left_comm, mul_assoc] using
        neg_abs_le (a i * flatOrthogonal i j * b j)

private lemma boost_null_length (z : (Fin 256 ⊕ Fin 256) → ℤ) (hz : z ≠ 0)
    (hnull : OMA.S_mo_219106.splitForm (fun i => (z i : ℝ)) = 0) :
    4 < ∑ i, (boost flatOrthogonal *ᵥ (fun j => (z j : ℝ))) i ^ 2 := by
  let a : Fin 256 → ℝ := fun i => (z (Sum.inl i) : ℝ)
  let b : Fin 256 → ℝ := fun i => (z (Sum.inr i) : ℝ)
  let k := squaredLength a
  let cross := a ⬝ᵥ (flatOrthogonal *ᵥ b)
  have hOt := flatOrthogonal_mul_transpose
  have hO := mul_eq_one_symm hOt
  have hk_b : squaredLength b = k := by
    change k - squaredLength b = 0 at hnull
    linarith
  have hk_one : 1 ≤ k := by
    have hnonzero : ∃ i, z i ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    obtain ⟨i | i, hi⟩ := hnonzero
    · exact squaredLength_int_one_le (z ∘ Sum.inl) i hi
    · rw [← hk_b]
      exact squaredLength_int_one_le (z ∘ Sum.inr) i hi
  have hcast : (fun i => (z i : ℝ)) = Sum.elim a b := by
    funext i
    cases i <;> rfl
  have hlen := boost_squaredLengths flatOrthogonal hO hOt a b
  change squaredLength ((boost flatOrthogonal *ᵥ Sum.elim a b) ∘ Sum.inl) =
      (25 / 16) * k + (9 / 16) * squaredLength b + (15 / 8) * cross ∧
    squaredLength ((boost flatOrthogonal *ᵥ Sum.elim a b) ∘ Sum.inr) =
      (25 / 16) * squaredLength b + (9 / 16) * k + (15 / 8) * cross at hlen
  rw [hk_b] at hlen
  rw [hcast, Fintype.sum_sum_type]
  change 4 < squaredLength ((boost flatOrthogonal *ᵥ Sum.elim a b) ∘ Sum.inl) +
    squaredLength ((boost flatOrthogonal *ᵥ Sum.elim a b) ∘ Sum.inr)
  rw [hlen.1, hlen.2]
  by_cases hk : k ≤ 8
  · have ha : (∑ i, |a i|) ≤ k := sum_abs_int_le_squaredLength (z ∘ Sum.inl)
    have hb : (∑ j, |b j|) ≤ k :=
      (sum_abs_int_le_squaredLength (z ∘ Sum.inr)).trans_eq hk_b
    have hprod := mul_le_mul ha hb (Finset.sum_nonneg fun j _ => abs_nonneg (b j))
      (show 0 ≤ k from zero_le_one.trans hk_one)
    have hcross : -(1 / 16 * (∑ i, |a i|) * (∑ j, |b j|)) ≤ cross :=
      flat_cross_lower_bound a b
    nlinarith [mul_nonneg (sub_nonneg.mpr hk_one) (sub_nonneg.mpr hk)]
  · have hnonneg : 0 ≤ squaredLength (fun i => 1 * a i + 1 * (flatOrthogonal *ᵥ b) i) := by
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [squaredLength_linear, squaredLength_mulVec flatOrthogonal hO, hk_b] at hnonneg
    change 0 ≤ (1 : ℝ) ^ 2 * k + 1 ^ 2 * k + (2 * 1 * 1) * cross at hnonneg
    linarith

end OMA.Mo219106

open OMA.Mo219106 in
theorem OMA.solution : type_of% @OMA.S_mo_219106.main := by
  have hOt := flatOrthogonal_mul_transpose
  have hO := mul_eq_one_symm hOt
  exact ⟨256, boost flatOrthogonal, by decide, boost_det flatOrthogonal hO,
    boost_preserves_splitForm flatOrthogonal hO hOt, boost_null_length⟩
