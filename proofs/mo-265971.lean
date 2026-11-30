import OMAStatements.S_mo_265971
import Mathlib

open Matrix OMA.S_mo_265971

namespace OMA.S_mo_265971_proof

lemma cs {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) (hA : A.PosDef)
    (w : m → ℝ) (i : m) :
    (w i) ^ 2 ≤ (A⁻¹ i i) * (w ⬝ᵥ A *ᵥ w) := by
  have hAs : Aᵀ = A := by
    have := hA.isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hunit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit
  set u : m → ℝ := A⁻¹ *ᵥ Pi.single i 1 with hu
  have hAu : A *ᵥ u = Pi.single i 1 := by
    rw [hu, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hui : u i = A⁻¹ i i := by
    simp [hu, Matrix.mulVec_single_one]
  have hc : 0 < A⁻¹ i i := hA.inv.diag_pos
  have h1 : w ⬝ᵥ A *ᵥ u = w i := by
    rw [hAu]; simp
  have h2 : u ⬝ᵥ A *ᵥ w = w i := by
    have e : u ᵥ* A = A *ᵥ u := by rw [← Matrix.vecMul_transpose, hAs]
    rw [Matrix.dotProduct_mulVec, e, hAu]
    simp
  have h3 : u ⬝ᵥ A *ᵥ u = A⁻¹ i i := by
    rw [hAu]; simp [hui]
  have key : ∀ t : ℝ, 0 ≤ (w ⬝ᵥ A *ᵥ w) - 2 * t * w i + t ^ 2 * A⁻¹ i i := by
    intro t
    have := hA.posSemidef.dotProduct_mulVec_nonneg (w - t • u)
    simp only [star_trivial] at this
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, h1, h2, h3] at this
    nlinarith [this]
  have := key (w i / A⁻¹ i i)
  have e : (w ⬝ᵥ A *ᵥ w) - 2 * (w i / A⁻¹ i i) * w i + (w i / A⁻¹ i i) ^ 2 * A⁻¹ i i
      = (w ⬝ᵥ A *ᵥ w) - (w i) ^ 2 / A⁻¹ i i := by
    field_simp
    ring
  rw [e, sub_nonneg, div_le_iff₀ hc] at this
  linarith

end OMA.S_mo_265971_proof

namespace OMA.S_mo_265971_proof

lemma gram_diag {n : ℕ} (A : Matrix (Index n) (Index n) ℝ) (W : Matrix (Index n) (Index n) ℤ)
    (j : Index n) :
    S_mo_265971.gram A W j j = (fun k => (W k j : ℝ)) ⬝ᵥ A *ᵥ (fun k => (W k j : ℝ)) := by
  simp only [S_mo_265971.gram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, dotProduct,
    Matrix.mulVec]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end OMA.S_mo_265971_proof

open OMA.S_mo_265971_proof in
theorem OMA.solution : type_of% @OMA.S_mo_265971.main := by
  intro n A μ hA hμ _ _
  have hs : Real.sqrt (μ ^ 2 - 1) ^ 2 = μ ^ 2 - 1 :=
    Real.sq_sqrt (by nlinarith)
  constructor
  · rintro ⟨W, R, hdet, hRR, hK⟩
    refine ⟨W, hdet, ?_, ?_⟩
    · intro i j
      have hjj : S_mo_265971.gram A W j j = μ := by
        rcases j with a | a <;> simp [hK, splitGram]
      rw [gram_diag] at hjj
      apply Real.abs_le_sqrt
      have := cs A hA (fun k => (W k j : ℝ)) i
      rw [hjj] at this
      linarith
    · simp only [hK, splitGram, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂,
        Matrix.toBlocks_fromBlocks₁₂]
      refine ⟨trivial, trivial, ?_⟩
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hRR, ← pow_two, hs]
  · rintro ⟨W, hdet, _, h11, h22, h12⟩
    have hAs : Aᵀ = A := by
      have := hA.isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    set K := S_mo_265971.gram A W with hKdef
    have hKs : Kᵀ = K := by
      simp only [hKdef, S_mo_265971.gram, Matrix.transpose_mul, Matrix.transpose_transpose, hAs,
        Matrix.mul_assoc]
    have h21 : K.toBlocks₂₁ = K.toBlocks₁₂ᵀ := by
      ext a b
      have := congrFun (congrFun hKs (Sum.inr a)) (Sum.inl b)
      simpa [Matrix.toBlocks₂₁, Matrix.toBlocks₁₂] using this.symm
    have hfull : K = Matrix.fromBlocks (μ • 1) K.toBlocks₁₂ K.toBlocks₁₂ᵀ (μ • 1) := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks K]
      rw [h11, h22, h21]
    rcases hμ.lt_or_eq with hlt | heq
    · have hpos : 0 < Real.sqrt (μ ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
      refine ⟨W, (Real.sqrt (μ ^ 2 - 1))⁻¹ • K.toBlocks₁₂, hdet, ?_, ?_⟩
      · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h12, smul_smul]
        have : ((Real.sqrt (μ ^ 2 - 1))⁻¹ * (Real.sqrt (μ ^ 2 - 1))⁻¹) * (μ ^ 2 - 1) = 1 := by
          rw [← mul_inv, ← pow_two, hs]
          exact inv_mul_cancel₀ (by nlinarith)
        rw [this, one_smul]
      · rw [S_mo_265971.splitGram]
        rw [← hKdef]
        conv_lhs => rw [hfull]
        simp only [Matrix.transpose_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    · have h0 : K.toBlocks₁₂ = 0 := by
        have h' : K.toBlocks₁₂ * K.toBlocks₁₂ᴴ = 0 := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, h12, ← heq]; simp
        exact Matrix.self_mul_conjTranspose_eq_zero.1 h'
      refine ⟨W, 1, hdet, by simp, ?_⟩
      rw [S_mo_265971.splitGram, ← hKdef]
      conv_lhs => rw [hfull]
      rw [h0, ← heq]
      simp
