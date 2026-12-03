import OMAStatements.S_arxiv_2205_03760

open OMA.S_arxiv_2205_03760
open Matrix

lemma regularizedGramUnit {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (γ : ℝ) (hγ : 0 < γ) :
    IsUnit (Sᵀ * S + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hGram : (Sᵀ * S).PosSemidef := by
    have ht : Sᴴ = Sᵀ := by
      ext i j
      exact star_trivial _
    rw [← ht]
    exact Matrix.posSemidef_conjTranspose_mul_self S
  have hReg : (γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    exact Matrix.PosDef.one.smul hγ
  exact (PosDef.posSemidef_add hGram hReg).isUnit

lemma regularizedMulVecBijective {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsUnit M) : Function.Bijective M.mulVec := by
  have hd : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hl : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hd
  have hr : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hd
  constructor
  · apply Function.LeftInverse.injective (g := M⁻¹.mulVec)
    intro x
    rw [Matrix.mulVec_mulVec, hl, Matrix.one_mulVec]
  · apply Function.RightInverse.surjective (g := M⁻¹.mulVec)
    intro x
    rw [Matrix.mulVec_mulVec, hr, Matrix.one_mulVec]

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_03760.main := by
  intro m n S γ hγ
  let A := Sᵀ * S + γ • (1 : Matrix (Fin n) (Fin n) ℝ)
  let B := S * Sᵀ + γ • (1 : Matrix (Fin m) (Fin m) ℝ)
  change Function.Bijective A.mulVec ∧ Function.Bijective B.mulVec ∧
    Sᵀ * B⁻¹ = A⁻¹ * Sᵀ ∧
    (∀ c : Fin m → ℝ, (A⁻¹ * Sᵀ) *ᵥ c = fun j => ∑ i, S i j * (B⁻¹ *ᵥ c) i) ∧
    1 - S * A⁻¹ * Sᵀ = γ • B⁻¹
  have hA : IsUnit A := regularizedGramUnit S γ hγ
  have hB : IsUnit B := by
    simpa [B] using regularizedGramUnit Sᵀ γ hγ
  have hAd : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hAl : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAd
  have hBr : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBd
  have hComm : A * Sᵀ = Sᵀ * B := by
    simp [A, B, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hInv : Sᵀ * B⁻¹ = A⁻¹ * Sᵀ := by
    calc
      Sᵀ * B⁻¹ = (A⁻¹ * A) * Sᵀ * B⁻¹ := by rw [hAl, Matrix.one_mul]
      _ = A⁻¹ * (A * Sᵀ) * B⁻¹ := by rw [Matrix.mul_assoc A⁻¹ A Sᵀ]
      _ = A⁻¹ * Sᵀ := by rw [hComm, ← Matrix.mul_assoc A⁻¹ Sᵀ B, Matrix.mul_assoc, hBr, Matrix.mul_one]
  refine ⟨regularizedMulVecBijective A hA, regularizedMulVecBijective B hB, hInv, ?_, ?_⟩
  · intro c
    rw [← hInv, ← Matrix.mulVec_mulVec]
    rfl
  · calc
      1 - S * A⁻¹ * Sᵀ = 1 - (S * Sᵀ) * B⁻¹ := by
        rw [Matrix.mul_assoc, ← hInv, ← Matrix.mul_assoc]
      _ = (B - S * Sᵀ) * B⁻¹ := by rw [Matrix.sub_mul, hBr]
      _ = γ • B⁻¹ := by simp [B, add_sub_cancel_left]
