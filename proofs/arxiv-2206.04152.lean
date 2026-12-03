import OMAStatements.S_arxiv_2206_04152

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04152.main := by
  classical
  intro G _ A₁ S₀ S₁ _ hgen _ hindex
  let _ := hindex
  -- The choice of left coset representatives is
  -- adapted from `OMA.finite_index_ball_cover` in GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.lean.
  have words (q : G ⧸ A₁) :
      ∃ l : List G, (∀ x ∈ l, x ∈ S₀ ∨ x⁻¹ ∈ S₀) ∧ l.prod = q.out := by
    have h : q.out ∈ (Subgroup.closure (S₀ : Set G)).toSubmonoid := by
      rw [hgen]
      exact Subgroup.mem_top _
    rw [Subgroup.closure_toSubmonoid] at h
    exact Submonoid.exists_list_of_mem_closure h
  choose word hletters hprod using words
  obtain ⟨N, hN⟩ := (Set.finite_range fun q => (word q).length).bddAbove
  refine ⟨N, ?_⟩
  intro v w
  -- A representative of the coset of v⁻¹w gives a path from v into wA₁.
  let q : G ⧸ A₁ := (v⁻¹ * w : G)
  refine ⟨word q, hletters q, hN (Set.mem_range_self q), ?_⟩
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul A₁ (v⁻¹ * w)
  refine ⟨a, a.property, ?_⟩
  rw [hprod q]
  change v * (QuotientGroup.mk (s := A₁) (v⁻¹ * w)).out = w * (a : G)
  rw [ha, ← mul_assoc, mul_inv_cancel_left]
