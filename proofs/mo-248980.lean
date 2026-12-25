import OMAStatements.S_mo_248980

open OMA.S_mo_248980

theorem OMA.solution : type_of% @OMA.S_mo_248980.main := by
  intro H_coh_M H_hom_M H_coh_B H_hom_B _ _ _ _ _ _ _ _ S
  have h1a : ∀ x : H_coh_M,
      (novikovV1 S x ↔ novikovV2 S x) ∧
      (novikovV1 S x ↔ x - S.L_M ∈ LinearMap.ker (assembly S)) := by
    intro x
    have hV12 : novikovV1 S x ↔ novikovV2 S x := by
      constructor
      · intro hv1 α
        rw [S.cup_cap_adj, S.cup_cap_adj, ← S.adj_f, ← S.adj_f, hv1]
      · intro hv2
        apply sub_eq_zero.mp
        apply S.evalB_nondeg
        intro α
        rw [map_sub, S.adj_f, S.adj_f, ← S.cup_cap_adj, ← S.cup_cap_adj, hv2 α, sub_self]
    have hV1ker : novikovV1 S x ↔ x - S.L_M ∈ LinearMap.ker (assembly S) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      rfl
    exact ⟨hV12, hV1ker⟩
  have h1b : ∀ h : S.HTEquiv,
      S.f_push (S.pushHom h) = S.f_push (S.capM S.L_M S.fundClassM) ↔
      novikovV1 S (S.pullLN h) := by
    intro h
    rw [← S.proj_formula h]
    rfl
  have h2 : ∀ L' : H_coh_M, L' - S.L_M ∈ S.posDeg →
      (novikovV1 S L' ∨ novikovV2 S L') →
      ∃ R : ℤ, R ≠ 0 ∧ ∀ k : ℤ, ∃ h : S.HTEquiv,
        S.pullLN h = S.L_M + ((k * R : ℤ) : ℚ) • (L' - S.L_M) := by
    intro L' hpos hnov
    have hv1 : novikovV1 S L' := hnov.elim id (h1a L').1.mpr
    have hker : assembly S (L' - S.L_M) = 0 := LinearMap.mem_ker.mp ((h1a L').2.mp hv1)
    obtain ⟨R, hR, hreal⟩ := S.davis (L' - S.L_M) hpos hker
    refine ⟨R, hR, fun k => ?_⟩
    obtain ⟨h, hh⟩ := hreal k
    exact ⟨h, sub_eq_iff_eq_add'.mp hh⟩
  have h3a : S.posDeg ⊓ LinearMap.ker (assembly S) ≤ Submodule.span ℚ (realizedDiffs S) := by
    intro L hL
    obtain ⟨hpos, hker⟩ := hL
    obtain ⟨R, hR, hreal⟩ := S.davis L hpos (LinearMap.mem_ker.mp hker)
    obtain ⟨h, hh⟩ := hreal 1
    have hR0 : (R : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hR
    have hmem : (R : ℚ) • L ∈ Submodule.span ℚ (realizedDiffs S) := by
      apply Submodule.subset_span
      refine ⟨h, ?_⟩
      simpa using hh.symm
    have hL_eq : L = (R : ℚ)⁻¹ • ((R : ℚ) • L) := by
      rw [inv_smul_smul₀ hR0]
    rw [hL_eq]
    exact Submodule.smul_mem _ _ hmem
  have h3b : ∀ L ∈ S.posDeg, L ≠ 0 → assembly S L = 0 →
      ∃ R : ℤ, R ≠ 0 ∧
        Function.Injective (fun k : ℤ => ((k * R : ℤ) : ℚ) • L) ∧
        ∀ k : ℤ, ((k * R : ℤ) : ℚ) • L ∈ realizedDiffs S := by
    intro L hpos hL0 hker
    obtain ⟨R, hR, hreal⟩ := S.davis L hpos hker
    refine ⟨R, hR, ?_, fun k => ?_⟩
    · intro k₁ k₂ hk
      dsimp only at hk
      have hsub : (((k₁ * R : ℤ) : ℚ) - ((k₂ * R : ℤ) : ℚ)) • L = 0 := by
        rw [sub_smul, hk, sub_self]
      by_contra hne
      have hne' : ((k₁ * R : ℤ) : ℚ) - ((k₂ * R : ℤ) : ℚ) ≠ 0 := by
        intro hc
        exact hne (mul_right_cancel₀ hR (Int.cast_injective (α := ℚ) (sub_eq_zero.mp hc)))
      have hLz : L = 0 := by
        rw [← inv_smul_smul₀ hne' L, hsub, smul_zero]
      exact hL0 hLz
    · obtain ⟨h, hh⟩ := hreal k
      exact ⟨h, hh.symm⟩
  have h4 : (∀ h : S.HTEquiv, novikovV1 S (S.pullLN h)) →
      Submodule.span ℚ (realizedDiffs S) = S.posDeg ⊓ LinearMap.ker (assembly S) := by
    intro hnov
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro d ⟨h, rfl⟩
      exact ⟨S.pullLN_sub_pos h, (h1a (S.pullLN h)).2.mp (hnov h)⟩
    · exact h3a
  exact ⟨h1a, h1b, h2, ⟨h3a, h3b⟩, h4⟩
