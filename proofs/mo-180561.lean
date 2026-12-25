import OMAStatements.S_mo_180561

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_180561.main := by
  intro g J hJ Γ hΓ
  have main : ∀ Q : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, Qᵀ = -Q →
      ((∀ M, Γ M → Mᵀ * Q * M = Q) ↔ ∃ c : ℤ, Q = c • J) := by
    intro Q hQ
    constructor
    swap
    · rintro ⟨c, rfl⟩ M hM
      rw [Matrix.mul_smul, Matrix.smul_mul, ((hΓ M).1 hM).1]
    intro hinv
    set P := Q.toBlocks₁₁ with hP
    set R := Q.toBlocks₁₂ with hR
    set T := Q.toBlocks₂₂ with hT
    have h21 : Q.toBlocks₂₁ = -Rᵀ := by
      ext i j
      have := congrFun (congrFun hQ (Sum.inl j)) (Sum.inr i)
      simp only [transpose_apply, neg_apply] at this
      simp only [hR, toBlocks₂₁, toBlocks₁₂, neg_apply, transpose_apply, of_apply]
      exact this
    have hQb : Q = fromBlocks P R (-Rᵀ) T := by
      rw [← h21, hP, hR, hT, fromBlocks_toBlocks]
    have upper : ∀ S : Matrix (Fin g) (Fin g) ℤ, Sᵀ = S →
        Γ (fromBlocks 1 ((2 : ℤ) • S) 0 1) := by
      intro S hS
      refine (hΓ _).2 ⟨?_, ?_⟩
      · rw [hJ, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
        simp [transpose_smul, hS]
        all_goals noncomm_ring
      · rintro (i | i) (j | j) <;> simp [Matrix.sub_apply, one_apply]
        all_goals (rw [two_mul, Matrix.add_apply]; omega)
    have lower : ∀ S : Matrix (Fin g) (Fin g) ℤ, Sᵀ = S →
        Γ (fromBlocks 1 0 ((2 : ℤ) • S) 1) := by
      intro S hS
      refine (hΓ _).2 ⟨?_, ?_⟩
      · rw [hJ, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
        simp [transpose_smul, hS]
        all_goals noncomm_ring
      · rintro (i | i) (j | j) <;> simp [Matrix.sub_apply, one_apply]
        all_goals (rw [two_mul, Matrix.add_apply]; omega)
    have eqU : ∀ S : Matrix (Fin g) (Fin g) ℤ, Sᵀ = S → P * S = 0 ∧ S * R = Rᵀ * S := by
      intro S hS
      have h := hinv _ (upper S hS)
      rw [hQb, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply] at h
      simp only [transpose_one, transpose_zero, transpose_smul, hS, Matrix.one_mul, Matrix.mul_one,
        Matrix.zero_mul, Matrix.mul_zero, add_zero] at h
      rw [fromBlocks_inj] at h
      obtain ⟨-, h12, -, h22⟩ := h
      have hPS : P * S = 0 := by
        have h' : (2 : ℤ) • (P * S) = 0 := by
          rw [Matrix.mul_smul] at h12
          exact add_eq_right.mp h12
        exact (smul_eq_zero.1 h').resolve_left (by norm_num)
      refine ⟨hPS, ?_⟩
      have h' : (2 : ℤ) • (S * R - Rᵀ * S) = 0 := by
        have e : ((2 : ℤ) • S * P + -Rᵀ) * ((2 : ℤ) • S) + ((2 : ℤ) • S * R + T)
            = (2 : ℤ) • (S * R - Rᵀ * S) + T := by
          have z : (2 : ℤ) • S * P * ((2 : ℤ) • S) = 0 := by
            rw [Matrix.mul_assoc, Matrix.mul_smul P, hPS, smul_zero, Matrix.mul_zero]
          rw [Matrix.add_mul, z, zero_add, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
            smul_sub]
          abel
        rw [e] at h22
        exact add_eq_right.mp h22
      have := (smul_eq_zero.1 h').resolve_left (by norm_num)
      exact sub_eq_zero.1 this
    have eqT : T = 0 := by
      have h := hinv _ (lower 1 transpose_one)
      rw [hQb, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply] at h
      simp only [transpose_one, transpose_zero, transpose_smul, Matrix.one_mul, Matrix.mul_one,
        Matrix.zero_mul, Matrix.mul_zero, zero_add] at h
      rw [fromBlocks_inj] at h
      obtain ⟨-, -, h21', -⟩ := h
      have h' : (2 : ℤ) • T = 0 := by
        rw [Matrix.mul_smul, Matrix.mul_one] at h21'
        exact add_eq_left.mp h21'
      exact (smul_eq_zero.1 h').resolve_left (by norm_num)
    have eqP : P = 0 := by
      simpa using (eqU 1 transpose_one).1
    have hsym : Rᵀ = R := by
      have := (eqU 1 transpose_one).2
      simpa using this.symm
    have hdiag : ∀ (S : Matrix (Fin g) (Fin g) ℤ), Sᵀ = S → S * R = R * S := by
      intro S hS
      have := (eqU S hS).2
      rwa [hsym] at this
    have hoff : ∀ i j, i ≠ j → R i j = 0 := by
      intro i j hij
      have h := hdiag (diagonal (Pi.single i 1)) (diagonal_transpose _)
      have := congrFun (congrFun h i) j
      rw [diagonal_mul, mul_diagonal] at this
      simpa [Pi.single_eq_of_ne hij.symm] using this
    have hsame : ∀ i j, R i i = R j j := by
      intro i j
      by_cases hij : i = j
      · rw [hij]
      set W : Matrix (Fin g) (Fin g) ℤ := single i j 1 + single j i 1 with hW
      have hWs : Wᵀ = W := by
        rw [hW, transpose_add, transpose_single, transpose_single, add_comm]
      have := congrFun (congrFun (hdiag W hWs) i) j
      rw [hW, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply, single_mul_apply_same,
        single_mul_apply_of_ne _ _ _ _ _ hij, mul_single_apply_same,
        mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hij)] at this
      simpa using this.symm
    have hc : ∃ c : ℤ, R = c • (1 : Matrix (Fin g) (Fin g) ℤ) := by
      rcases isEmpty_or_nonempty (Fin g) with h | ⟨⟨i0⟩⟩
      · exact ⟨0, by ext i; exact (h.false i).elim⟩
      refine ⟨R i0 i0, ?_⟩
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [hsame i i0]
      · simp [hoff i j hij, one_apply_ne hij]
    obtain ⟨c, hc⟩ := hc
    refine ⟨c, ?_⟩
    rw [hQb, eqP, eqT, hc, hJ, fromBlocks_smul]
    simp
  refine ⟨main, ?_⟩
  intro X act F halt htriv heq x
  refine (main (F x) (halt x)).1 (fun M hM => ?_)
  have h := heq M hM x
  rwa [htriv M hM x] at h
