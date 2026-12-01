import OMAStatements.S_mo_480666

theorem OMA.solution : type_of% @OMA.S_mo_480666.main := by
  constructor
  · intro E V _ _ v e
    -- The coordinate forms of a basis separate points.
    -- adapted from `exists_dual_ne_zero` in Green19.green_19.R1.H1.lean
    have hdual : (∀ F : V →ₗ[ℝ] ℝ, F (v e) = 0) ↔ v e = 0 := by
      constructor
      · intro h
        let b := Module.Basis.ofVectorSpace ℝ V
        apply b.repr.injective
        ext i
        simpa using h (b.coord i)
      · intro h F
        rw [h, map_zero]
    rw [hdual]
    -- Nonzero scalars act injectively.
    constructor
    · constructor
      · rintro ⟨c, hc, h⟩
        exact (smul_eq_zero.mp h).resolve_left (ne_of_gt hc)
      · intro h
        exact ⟨1, zero_lt_one, by simp [h]⟩
    · constructor
      · rintro ⟨c, hc, h⟩
        exact (smul_eq_zero.mp h).resolve_left (ne_of_lt hc)
      · intro h
        exact ⟨-1, neg_lt_zero.mpr zero_lt_one, by simp [h]⟩
  · intro ι _ tail head
    constructor
    · intro h
      by_contra hne
      -- Distinct endpoints give value one at the head.
      have hhead := congrFun h head
      simp [OMA.S_mo_480666.incidence, Ne.symm hne] at hhead
    · rintro rfl
      exact sub_self _
