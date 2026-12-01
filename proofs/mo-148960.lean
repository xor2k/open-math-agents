import OMAStatements.S_mo_148960

open NumberField OMA.S_mo_148960

private abbrev RealQuadratic := QuadraticAlgebra ℚ 2 0

-- adapted from `nonsquareTwoFact` in proofs/mo-428070.lean
private instance : Fact (∀ r : ℚ, r ^ 2 ≠ (2 : ℚ) + 0 * r) := by
  constructor
  intro r h
  have hn : ¬ IsSquare (2 : ℚ) := by norm_num
  exact hn ⟨r, by simpa [pow_two] using h.symm⟩

private instance : NumberField RealQuadratic where

private theorem realQuadratic_not_cm : ¬ IsCMField RealQuadratic := by
  intro hcm
  let f : RealQuadratic →ₐ[ℚ] ℝ :=
    QuadraticAlgebra.lift ⟨Real.sqrt 2, by simp⟩
  let σ : RealQuadratic →+* ℂ := Complex.ofRealHom.comp f.toRingHom
  apply IsTotallyComplex.complexEmbedding_not_isReal σ
  rw [ComplexEmbedding.isReal_iff]
  ext1 x
  simp [σ, ComplexEmbedding.conjugate_coe_eq]

/-- Two copies of the rational structure of type `(0, 0)` have endomorphism algebra
`M₂(ℚ)`, which contains the real quadratic field `ℚ(√2)` by left multiplication. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_148960.main) := by
  intro h
  let H (p : ℤ) : Submodule ℂ (Fin 2 → ℂ) := if p = 0 then ⊤ else ⊥
  have hH : IsHodgeStructure 2 0 H := by
    constructor
    · refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
      · intro p
        by_cases hp : p = 0
        · subst p
          simp [H, iSup_eq_bot]
        · simp [H, hp]
      · apply top_unique
        simpa [H] using (le_iSup H (0 : ℤ))
    · intro p v hv
      by_cases hp : p = 0
      · simp [H, hp]
      · have hv0 : v = 0 := by simpa [H, hp] using hv
        simp [hv0]
  have hEndo (M : Matrix (Fin 2) (Fin 2) ℚ) : IsHodgeEndo 2 H M := by
    intro p v hv
    by_cases hp : p = 0
    · simp [H, hp]
    · have hv0 : v = 0 := by simpa [H, hp] using hv
      simp [hv0]
  exact realQuadratic_not_cm (h 2 0 H hH RealQuadratic
    (QuadraticAlgebra.finrank_eq_two 2 0)
    ⟨Algebra.leftMulMatrix (QuadraticAlgebra.basis 2 0), fun _ ↦ hEndo _⟩)
