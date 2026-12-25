import OMAStatements.S_mo_332603

open OMA.S_mo_332603

private lemma J_transpose (p q : ℕ) : (J p q).transpose = J p q := by
  simp [J, Matrix.fromBlocks_transpose]

private lemma J_mul_J (p q : ℕ) : J p q * J p q = 1 := by
  simp [J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

private lemma bracket_mem_soPQ {p q : ℕ} {X Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ}
    (hX : X ∈ soPQ p q) (hY : Y ∈ soPQ p q) : X * Y - Y * X ∈ soPQ p q := by
  change (X * Y - Y * X).transpose * J p q + J p q * (X * Y - Y * X) = 0
  have hXt : X.transpose * J p q = -(J p q * X) := eq_neg_of_add_eq_zero_left hX
  have hYt : Y.transpose * J p q = -(J p q * Y) := eq_neg_of_add_eq_zero_left hY
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, sub_mul, mul_sub]
  have h1 : Y.transpose * X.transpose * J p q = J p q * (Y * X) := by
    calc
      Y.transpose * X.transpose * J p q = Y.transpose * (X.transpose * J p q) := by rw [mul_assoc]
      _ = Y.transpose * (-(J p q * X)) := by rw [hXt]
      _ = -(Y.transpose * J p q) * X := by simp [mul_assoc]
      _ = -(-(J p q * Y)) * X := by rw [hYt]
      _ = J p q * (Y * X) := by simp [mul_assoc]
  have h2 : X.transpose * Y.transpose * J p q = J p q * (X * Y) := by
    calc
      X.transpose * Y.transpose * J p q = X.transpose * (Y.transpose * J p q) := by rw [mul_assoc]
      _ = X.transpose * (-(J p q * Y)) := by rw [hYt]
      _ = -(X.transpose * J p q) * Y := by simp [mul_assoc]
      _ = -(-(J p q * X)) * Y := by rw [hXt]
      _ = J p q * (X * Y) := by simp [mul_assoc]
  rw [h1, h2]
  abel

private def pEquiv (p q : ℕ) : Matrix (Fin p) (Fin q) ℝ ≃ₗ[ℝ] pSub p q where
  toFun B :=
    ⟨Matrix.fromBlocks 0 B B.transpose 0, by
      refine ⟨?_, ?_⟩
      · change (Matrix.fromBlocks 0 B B.transpose 0).transpose * J p q +
            J p q * Matrix.fromBlocks 0 B B.transpose 0 = 0
        simp [J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
          Matrix.fromBlocks_zero]
      · simp [Matrix.fromBlocks_transpose]⟩
  invFun X := X.1.toBlocks₁₂
  left_inv B := by
    simp [Matrix.toBlocks_fromBlocks₁₂]
  right_inv X := by
    apply Subtype.ext
    have hX : X.1.transpose * J p q + J p q * X.1 = 0 := X.2.1
    have hsym : X.1.transpose = X.1 := X.2.2
    rw [hsym] at hX
    have hblk := Matrix.fromBlocks_toBlocks X.1
    rw [← hblk] at hX ⊢
    simp [J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add] at hX
    have h11 : X.1.toBlocks₁₁ = 0 := by
      ext i j
      have := congrArg (fun M => M (Sum.inl i) (Sum.inl j)) hX
      simp [Matrix.fromBlocks_apply₁₁] at this
      change X.1.toBlocks₁₁ i j = 0
      linarith
    have h22 : X.1.toBlocks₂₂ = 0 := by
      ext i j
      have := congrArg (fun M => M (Sum.inr i) (Sum.inr j)) hX
      simp [Matrix.fromBlocks_apply₂₂] at this
      change X.1.toBlocks₂₂ i j = 0
      linarith
    have hsym_blk : (Matrix.fromBlocks X.1.toBlocks₁₁ X.1.toBlocks₁₂ X.1.toBlocks₂₁ X.1.toBlocks₂₂).transpose =
        Matrix.fromBlocks X.1.toBlocks₁₁ X.1.toBlocks₁₂ X.1.toBlocks₂₁ X.1.toBlocks₂₂ := by
      rwa [hblk]
    rw [Matrix.fromBlocks_transpose] at hsym_blk
    have h21 : X.1.toBlocks₁₂.transpose = X.1.toBlocks₂₁ := by
      ext i j
      have := congrArg (fun M => M (Sum.inr i) (Sum.inl j)) hsym_blk
      simpa [Matrix.fromBlocks_apply₂₁] using this
    simp [h11, h22, h21]
  map_add' B₁ B₂ := by
    apply Subtype.ext
    simp [Matrix.fromBlocks_add, Matrix.transpose_add]
  map_smul' c B := by
    apply Subtype.ext
    simp [Matrix.fromBlocks_smul, Matrix.transpose_smul]

theorem OMA.solution : type_of% @OMA.S_mo_332603.main := by
  intro p q
  have hT_mem : ∀ X ∈ soPQ p q, X.transpose ∈ soPQ p q := by
    intro X hX
    change X.transpose.transpose * J p q + J p q * X.transpose = 0
    rw [Matrix.transpose_transpose]
    have h1 : J p q * (X.transpose * J p q + J p q * X) * J p q = 0 := by
      rw [hX]; simp
    have h2 : J p q * (X.transpose * J p q + J p q * X) * J p q =
        J p q * X.transpose + X * J p q := by
      calc
        J p q * (X.transpose * J p q + J p q * X) * J p q
            = J p q * (X.transpose * J p q) * J p q + J p q * (J p q * X) * J p q := by
                rw [mul_add, add_mul]
        _ = (J p q * X.transpose) * (J p q * J p q) + (J p q * J p q) * (X * J p q) := by
              simp only [mul_assoc]
        _ = J p q * X.transpose + X * J p q := by rw [J_mul_J, mul_one, one_mul]
    rw [h2, add_comm] at h1
    exact h1
  refine ⟨hT_mem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext X
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · rintro ⟨⟨_, hXt1⟩, ⟨_, hXt2⟩⟩
      have h : -X = X := hXt1.symm.trans hXt2
      ext i j
      have hij := congrArg (fun M => M i j) h
      change -X i j = X i j at hij
      change X i j = 0
      linarith
    · rintro rfl
      exact ⟨(kSub p q).zero_mem, (pSub p q).zero_mem⟩
  · apply le_antisymm
    · exact sup_le (fun X hX => hX.1) (fun X hX => hX.1)
    · intro X hX
      have hsplit : X = (1 / 2 : ℝ) • (X - X.transpose) + (1 / 2 : ℝ) • (X + X.transpose) := by
        ext i j; simp; ring
      rw [hsplit]
      apply Submodule.add_mem
      · apply Submodule.mem_sup_left
        refine ⟨(soPQ p q).smul_mem _ ((soPQ p q).sub_mem hX (hT_mem X hX)), ?_⟩
        simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose]
        ext i j; simp; ring
      · apply Submodule.mem_sup_right
        refine ⟨(soPQ p q).smul_mem _ ((soPQ p q).add_mem hX (hT_mem X hX)), ?_⟩
        simp [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  · intro X ⟨hX, hXt⟩ Y ⟨hY, hYt⟩
    refine ⟨bracket_mem_soPQ hX hY, ?_⟩
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hXt, hYt]
    simp [mul_neg, neg_mul, sub_eq_add_neg, add_comm]
  · intro X ⟨hX, hXt⟩ Y ⟨hY, hYt⟩
    refine ⟨bracket_mem_soPQ hX hY, ?_⟩
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hXt, hYt]
    simp [mul_neg, neg_mul, sub_eq_add_neg, add_comm]
  · intro X ⟨hX, hXt⟩ Y ⟨hY, hYt⟩
    refine ⟨bracket_mem_soPQ hX hY, ?_⟩
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hXt, hYt]
    abel
  · rw [← (pEquiv p q).finrank_eq, Module.finrank_matrix]
    simp
