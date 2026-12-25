import OMAStatements.S_mo_244784

/-!
Source: https://mathoverflow.net/questions/244784
Credit: @Student, @Kay0k1

Proof of the RO(C_2) / RO(C_2 x C_2) diagonal restriction and loop-twist
identities, plus the sign-character twist law for G-actions.

Scope caveat: Formalizes the algebraic RO(G)-grading, diagonal restriction,
and character-twist mechanism. Does not formalize genuine G-spectra.
-/

open OMA.S_mo_244784

theorem OMA.solution : type_of% @OMA.S_mo_244784.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- sigma^2 = 1
    simp [roc2Mul, sigma, roc2One]
  · -- sigma1^2 = 1, sigma2^2 = 1, commutativity
    refine ⟨?_, ?_, ?_⟩ <;> simp [roc2x2Mul, sigma1, sigma2, roc2x2One]
  · -- diagRes is a dimension-preserving ring homomorphism
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [diagRes, roc2x2One, roc2One]
    · intro x y; cases x; cases y; simp [diagRes, roc2x2Add, roc2Add]; exact ⟨by ring, by ring⟩
    · intro x y; cases x; cases y; simp [diagRes, roc2x2Mul, roc2Mul]; exact ⟨by ring, by ring⟩
    · intro x; simp [dimC2, dimC2x2, diagRes]; ring
  · -- diagRes(sigma2) - 1 = (-1, 1) and Z-action properties
    refine ⟨?_, ?_⟩
    · simp [roc2Add, roc2Neg, diagRes, sigma2, roc2One, loopShift]
    · intro n x
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [dimC2, loopTwistPow]; try ring
      · simp [fixDimC2, loopTwistPow]
      · cases x; simp [loopTwistPow]
      · intro m; cases x; simp [loopTwistPow]; exact ⟨by ring, by ring⟩
  · -- Character twist on G-actions
    intro G M _ _ χ ρ h1 hmul
    refine ⟨?_, ?_, ?_⟩
    · intro m
      simp [twistAction, h1]
    · intro g h m
      simp only [twistAction, map_mul, Units.val_mul, hmul, map_zsmul, mul_zsmul]
    · intro χ₁ χ₂ g m
      simp only [twistAction, MonoidHom.mul_apply, Units.val_mul, mul_zsmul]
