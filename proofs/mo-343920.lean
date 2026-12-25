import OMAStatements.S_mo_343920

open Matrix OMA.S_mo_343920

variable {g : ℕ} {R : Type} [CommRing R]

private lemma symp_iff (A B C D : Matrix (Fin g) (Fin g) R) :
    fromBlocks A B C D ∈ symplecticGroup (Fin g) R ↔
      B * Aᵀ = A * Bᵀ ∧ B * Cᵀ - A * Dᵀ = -1 ∧ D * Aᵀ - C * Bᵀ = 1 ∧ D * Cᵀ = C * Dᵀ := by
  rw [SymplecticGroup.mem_iff, Matrix.J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul, ← sub_eq_add_neg, sub_eq_zero]

private lemma symp_transposed (A B C D : Matrix (Fin g) (Fin g) R)
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin g) R) :
    Aᵀ * C = Cᵀ * A ∧ Aᵀ * D - Cᵀ * B = 1 ∧ Bᵀ * D = Dᵀ * B := by
  have h' := SymplecticGroup.transpose_mem h
  rw [fromBlocks_transpose, symp_iff] at h'
  simp only [transpose_transpose] at h'
  obtain ⟨h1, _, h3, h4⟩ := h'
  have h3' := congrArg Matrix.transpose h3
  rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    transpose_one] at h3'
  exact ⟨h1.symm, h3', h4.symm⟩

private lemma handlebody_units (P : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R)
    (h : Handlebody P) : IsUnit P.toBlocks₁₁.det ∧ IsUnit P.toBlocks₂₂.det := by
  obtain ⟨hs, h0⟩ := h
  rw [← fromBlocks_toBlocks P, h0] at hs
  have h2 := (symp_transposed _ _ _ _ hs).2.1
  rw [transpose_zero, Matrix.zero_mul, sub_zero] at h2
  have h3 := congrArg det h2
  rw [det_mul, det_transpose, det_one] at h3
  exact ⟨IsUnit.of_mul_eq_one _ h3, IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h3)⟩

private lemma block_coset (P M Q : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R)
    (hP : P.toBlocks₂₁ = 0) (hQ : Q.toBlocks₂₁ = 0) :
    (P * M * Q).toBlocks₂₁ = P.toBlocks₂₂ * M.toBlocks₂₁ * Q.toBlocks₁₁ := by
  conv_lhs => rw [← fromBlocks_toBlocks P, ← fromBlocks_toBlocks M, ← fromBlocks_toBlocks Q, hP, hQ]
  rw [fromBlocks_multiply, fromBlocks_multiply, toBlocks_fromBlocks₂₁]
  simp only [Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero]

private lemma coker_equiv (U C V : Matrix (Fin g) (Fin g) R) (hU : IsUnit U.det)
    (hV : IsUnit V.det) :
    Nonempty (((Fin g → R) ⧸ LinearMap.range (mulVecLin (U * C * V))) ≃ₗ[R]
      ((Fin g → R) ⧸ LinearMap.range (mulVecLin C))) := by
  let e : (Fin g → R) ≃ₗ[R] (Fin g → R) := Matrix.toLinearEquiv' U (U.invertibleOfIsUnitDet hU)
  have he : (e : (Fin g → R) →ₗ[R] (Fin g → R)) = mulVecLin U := by
    apply LinearMap.ext
    intro x
    rfl
  have hVs : Function.Surjective (mulVecLin V) := by
    have := (mulVec_surjective_iff_isUnit (A := V)).2 ((isUnit_iff_isUnit_det V).2 hV)
    exact this
  have hr : Submodule.map (e : (Fin g → R) →ₗ[R] (Fin g → R)) (LinearMap.range (mulVecLin C))
      = LinearMap.range (mulVecLin (U * C * V)) := by
    rw [he, mulVecLin_mul, mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 hVs), LinearMap.range_comp]
  exact ⟨(Submodule.Quotient.equiv _ _ e hr).symm⟩

private lemma sub_iff (C : Matrix (Fin g) (Fin g) R) :
    Subsingleton ((Fin g → R) ⧸ LinearMap.range (mulVecLin C)) ↔ IsUnit C.det := by
  rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top, ← isUnit_iff_isUnit_det,
    ← mulVec_surjective_iff_isUnit]
  rfl

private lemma coset (P M Q : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R)
    (hP : Handlebody P) (hQ : Handlebody Q) : Nonempty (H1 (P * M * Q) ≃ₗ[R] H1 M) := by
  unfold H1
  rw [block_coset P M Q hP.2 hQ.2]
  exact coker_equiv _ _ _ (handlebody_units P hP).2 (handlebody_units Q hQ).1

private lemma factor (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R)
    (hM : M ∈ symplecticGroup (Fin g) R) (hC : IsUnit M.toBlocks₂₁.det) :
    ∃ P Q, Handlebody P ∧ Handlebody Q ∧ M = P * Matrix.J (Fin g) R * Q := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, M = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks M).symm⟩
  rw [toBlocks_fromBlocks₂₁] at hC
  obtain ⟨hAC, hAD, _⟩ := symp_transposed _ _ _ _ hM
  have hCD : D * Cᵀ = C * Dᵀ := ((symp_iff A B C D).1 hM).2.2.2
  have hCt : IsUnit Cᵀ.det := by rwa [det_transpose]
  have c1 : C * C⁻¹ = 1 := mul_nonsing_inv C hC
  have c2 : C⁻¹ * C = 1 := nonsing_inv_mul C hC
  have t1 : Cᵀ * (C⁻¹)ᵀ = 1 := by rw [← transpose_mul, c2, transpose_one]
  have t2 : (C⁻¹)ᵀ * Cᵀ = 1 := by rw [← transpose_mul, c1, transpose_one]
  -- X = A C⁻¹ is symmetric
  have hX : (A * C⁻¹)ᵀ = A * C⁻¹ := by
    have h1 : (C⁻¹)ᵀ * (Aᵀ * C) * C⁻¹ = (C⁻¹)ᵀ * (Cᵀ * A) * C⁻¹ := by rw [hAC]
    have h2 : (C⁻¹)ᵀ * (Aᵀ * C) * C⁻¹ = (C⁻¹)ᵀ * Aᵀ := by
      simp only [Matrix.mul_assoc, c1, Matrix.mul_one]
    have h3 : (C⁻¹)ᵀ * (Cᵀ * A) * C⁻¹ = A * C⁻¹ := by
      rw [← Matrix.mul_assoc (C⁻¹)ᵀ, t2, Matrix.one_mul]
    rw [transpose_mul, ← h2, h1, h3]
  have hB : B = A * C⁻¹ * D - (C⁻¹)ᵀ := by
    have h1 : Cᵀ * B = Aᵀ * D - 1 := by rw [← hAD]; abel
    have h2 : B = (C⁻¹)ᵀ * (Cᵀ * B) := by rw [← Matrix.mul_assoc, t2, Matrix.one_mul]
    rw [h2, h1, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul, hX]
  refine ⟨fromBlocks 1 (A * C⁻¹) 0 1, fromBlocks C D 0 (C⁻¹)ᵀ, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [symp_iff]
    simp [hX]
  · rw [toBlocks_fromBlocks₂₁]
  · rw [symp_iff]
    refine ⟨hCD, ?_, ?_, by simp⟩
    · simp [c1]
    · simp [t2]
  · rw [toBlocks_fromBlocks₂₁]
  · rw [Matrix.J, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, zero_add,
      add_zero, Matrix.mul_neg, Matrix.neg_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, c2, Matrix.mul_one]
    · rw [hB]; abel
    · simp
    · simp

private lemma J_block : (Matrix.J (Fin g) R).toBlocks₂₁ = 1 := by
  rw [Matrix.J, toBlocks_fromBlocks₂₁]

theorem OMA.solution : type_of% @OMA.S_mo_343920.main := by
  intro g R _
  refine ⟨fun P M Q hP hQ => coset P M Q hP hQ, ?_, ?_, ?_⟩
  · intro M hM
    have h1 : Subsingleton (H1 M) ↔ IsUnit M.toBlocks₂₁.det := sub_iff _
    refine ⟨h1, ?_, ?_⟩
    · intro h
      exact factor M hM (h1.1 h)
    · rintro ⟨P, Q, hP, hQ, rfl⟩
      obtain ⟨e⟩ := coset P (Matrix.J (Fin g) R) Q hP hQ
      have : Subsingleton (H1 (Matrix.J (Fin g) R)) := by
        refine (sub_iff _).2 ?_
        rw [J_block, det_one]
        exact isUnit_one
      exact e.toEquiv.subsingleton
  · intro S _ f K hK
    have hmap : (Matrix.J (Fin g) R * K).map f = Matrix.J (Fin g) S := by
      rw [Matrix.map_mul, hK, Matrix.mul_one, Matrix.J, fromBlocks_map, Matrix.J]
      have h1 : (-1 : Matrix (Fin g) (Fin g) R).map f = -1 := by
        have := map_neg (f.mapMatrix (m := Fin g)) 1
        rw [map_one] at this
        exact this
      rw [h1, Matrix.map_zero _ (map_zero f), Matrix.map_one _ (map_zero f) (map_one f)]
    refine ⟨?_, ?_⟩
    · rw [hmap]
      refine (sub_iff _).2 ?_
      rw [J_block, det_one]
      exact isUnit_one
    · unfold H1
      rw [hK]
      have h0 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) S).toBlocks₂₁ = 0 := by
        rw [← fromBlocks_one, toBlocks_fromBlocks₂₁]
      rw [h0]
      refine ⟨Submodule.quotEquivOfEqBot _ ?_⟩
      rw [mulVecLin_zero, LinearMap.range_zero]
  · intro T hT
    rw [symp_iff]
    simp [hT]
