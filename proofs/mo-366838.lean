import OMAStatements.S_mo_366838

open OMA.S_mo_366838

private lemma fromBlocks_toBlocks₂₂_add {r h : ℕ} {R : Type} [CommRing R]
    (A B : Matrix (Idx r h) (Idx r h) R) :
    (A + B).toBlocks₂₂ = A.toBlocks₂₂ + B.toBlocks₂₂ := rfl

private lemma fromBlocks_toBlocks₂₂_neg {r h : ℕ} {R : Type} [CommRing R]
    (A : Matrix (Idx r h) (Idx r h) R) :
    (-A).toBlocks₂₂ = -A.toBlocks₂₂ := rfl

private lemma toBlocks₂₂_mul {r h : ℕ} {R : Type} [CommRing R]
    (A B : Matrix (Idx r h) (Idx r h) R) :
    (A * B).toBlocks₂₂ = A.toBlocks₂₁ * B.toBlocks₁₂ + A.toBlocks₂₂ * B.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂,
    Matrix.mul_apply, Fintype.sum_sum_type]

private lemma toBlocks₂₂_transpose_mul {r h : ℕ} {R : Type} [CommRing R]
    (A B : Matrix (Idx r h) (Idx r h) R) :
    (A.transpose * B).toBlocks₂₂ =
      A.toBlocks₁₂.transpose * B.toBlocks₁₂ + A.toBlocks₂₂.transpose * B.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₂₂, Matrix.toBlocks₁₂,
    Matrix.mul_apply, Fintype.sum_sum_type]

theorem OMA.solution : type_of% @OMA.S_mo_366838.main := by
  intro R _ r h
  have hemb_sympl : ∀ (M : Matrix (SymplIdx h) (SymplIdx h) R),
      IsSympl M → IsSymplP (embMat r h M) := by
    intro M hM
    unfold IsSympl at hM
    unfold IsSymplP embMat JP J at *
    rw [← Matrix.fromBlocks_toBlocks M] at hM
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hM ⊢
    simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_one, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_add, neg_zero] at hM ⊢
    have h11 := congrArg Matrix.toBlocks₁₁ hM
    have h12 := congrArg Matrix.toBlocks₁₂ hM
    have h21 := congrArg Matrix.toBlocks₂₁ hM
    have h22 := congrArg Matrix.toBlocks₂₂ hM
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
      Matrix.fromBlocks_inj] at h11 h12 h21 h22 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Matrix.fromBlocks_zero (α := R)]
      exact Matrix.fromBlocks_inj.mpr ⟨rfl, rfl, rfl, by simpa [add_comm] using h11⟩
    · rw [← Matrix.fromBlocks_one (α := R)]
      exact Matrix.fromBlocks_inj.mpr ⟨rfl, rfl, rfl, by simpa [add_comm] using h12⟩
    · rw [← Matrix.fromBlocks_one (α := R), Matrix.fromBlocks_neg, neg_zero]
      exact Matrix.fromBlocks_inj.mpr ⟨rfl, rfl, neg_zero.symm, by simpa [add_comm] using h21⟩
    · rw [← Matrix.fromBlocks_zero (α := R)]
      exact Matrix.fromBlocks_inj.mpr ⟨rfl, rfl, rfl, by simpa [add_comm] using h22⟩
  have hproj_emb : ∀ (M : Matrix (SymplIdx h) (SymplIdx h) R),
      projMat r h (embMat r h M) = M := by
    intro M
    unfold projMat embMat
    simp [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂, Matrix.fromBlocks_toBlocks]
  have hemb_mul : ∀ (M N : Matrix (SymplIdx h) (SymplIdx h) R),
      embMat r h (M * N) = embMat r h M * embMat r h N := by
    intro M N
    unfold embMat
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks N,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
      Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_one, add_zero, zero_add, Matrix.fromBlocks_add]
  have hproj_mul : ∀ (M N : Matrix (PIdx r h) (PIdx r h) R),
      IsParabolic r h M → IsParabolic r h N →
      projMat r h (M * N) = projMat r h M * projMat r h N := by
    intro M N hM hN
    rcases hM with ⟨_, hM1, hM2, hM3, hM4, hM5, hM6⟩
    rcases hN with ⟨_, hN1, hN2, hN3, hN4, hN5, hN6⟩
    unfold projMat
    rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks N]
    simp only [Matrix.fromBlocks_multiply,
      Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
      fromBlocks_toBlocks₂₂_add, toBlocks₂₂_mul,
      hM1, hM2, hM5, hN4, hN6,
      Matrix.zero_mul, Matrix.mul_zero, zero_add]
  have hproj_sympl : ∀ (M : Matrix (PIdx r h) (PIdx r h) R),
      IsParabolic r h M → IsSympl (projMat r h M) := by
    intro M hM
    rcases hM with ⟨hS, _, _, _, hM4, _, hM6⟩
    unfold IsSymplP JP at hS
    unfold IsSympl J projMat
    rw [← Matrix.fromBlocks_toBlocks M] at hS
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply] at hS ⊢
    have h11 := congrArg (fun X => X.toBlocks₁₁.toBlocks₂₂) hS
    have h12 := congrArg (fun X => X.toBlocks₁₂.toBlocks₂₂) hS
    have h21 := congrArg (fun X => X.toBlocks₂₁.toBlocks₂₂) hS
    have h22 := congrArg (fun X => X.toBlocks₂₂.toBlocks₂₂) hS
    have h1_blk : (1 : Matrix (Idx r h) (Idx r h) R).toBlocks₂₂ = 1 := by
      ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
    have h0_blk : (0 : Matrix (Idx r h) (Idx r h) R).toBlocks₂₂ = 0 := rfl
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one,
      add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
      fromBlocks_toBlocks₂₂_add, fromBlocks_toBlocks₂₂_neg,
      toBlocks₂₂_transpose_mul, h1_blk, h0_blk,
      hM4, hM6, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
      zero_add, add_zero] at h11 h12 h21 h22
    refine Matrix.fromBlocks_inj.mpr ⟨?_, ?_, ?_, ?_⟩
    · simpa [add_comm] using h11
    · simpa [add_comm] using h12
    · simpa [add_comm] using h21
    · simpa [add_comm] using h22
  have hemb_para : ∀ (M : Matrix (SymplIdx h) (SymplIdx h) R),
      IsParabolic r h (embMat r h M) ↔ IsSympl M := by
    intro M
    constructor
    · intro hP
      have := hproj_sympl (embMat r h M) hP
      rwa [hproj_emb] at this
    · intro hM
      refine ⟨hemb_sympl M hM, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [embMat, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
          Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]
  refine ⟨hemb_sympl, hemb_para, hproj_emb, hemb_mul, hproj_mul, hproj_sympl, ?_⟩
  intro _ hr
  set i0 : Idx r h := Sum.inl ⟨0, hr⟩
  set E : Matrix (Idx r h) (Idx r h) R := Matrix.single i0 i0 1
  have hE_symm : E.transpose = E := by
    ext a b; simp [E, Matrix.single_apply, and_comm]
  have hcusp : cuspTrans r h R hr =
      Matrix.fromBlocks (1 : Matrix (Idx r h) (Idx r h) R) E 0 1 := by
    ext a b
    cases a <;> cases b <;>
      simp [cuspTrans, E, i0, Matrix.single_apply, Matrix.one_apply]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold IsSymplP JP
      rw [hcusp, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero,
        Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg,
        hE_symm, neg_add_cancel, neg_zero]
    · rw [hcusp, Matrix.toBlocks_fromBlocks₁₁]; ext a b; simp [Matrix.toBlocks₂₁]
    · rw [hcusp, Matrix.toBlocks_fromBlocks₁₂]; ext a b; simp [E, i0, Matrix.toBlocks₂₁]
    · rw [hcusp, Matrix.toBlocks_fromBlocks₂₁]; rfl
    · rw [hcusp, Matrix.toBlocks_fromBlocks₂₁]; rfl
    · rw [hcusp, Matrix.toBlocks_fromBlocks₂₁]; rfl
    · rw [hcusp, Matrix.toBlocks_fromBlocks₂₂]; ext a b; simp [Matrix.toBlocks₁₂]
  · unfold projMat
    rw [hcusp]
    ext a b
    cases a <;> cases b <;> simp [E, i0, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.single_apply, Matrix.one_apply]
  · intro heq
    have := congrFun (congrFun heq (Sum.inl i0)) (Sum.inr i0)
    simp [cuspTrans, i0] at this
