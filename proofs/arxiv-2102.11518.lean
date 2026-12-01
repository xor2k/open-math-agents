import OMAStatements.S_arxiv_2102_11518

open OMA.S_arxiv_2102_11518

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_11518.main := by
  classical
  intro E L _ _ _ _ _ _ c Φ n q _ hpair hq _
  have hstabilizer :
      embeddingStabilizer (reducedSignature Φ q) ⊓
          embeddingStabilizer (fun τ => τ ∈ Φ) ≤
        embeddingStabilizer (signature Φ n q) := by
    intro σ hσ
    rcases Subgroup.mem_inf.mp hσ with ⟨hreduced, htype⟩
    change ∀ τ, reducedSignature Φ q (σ.toAlgHom.comp τ) = reducedSignature Φ q τ at hreduced
    change ∀ τ, (σ.toAlgHom.comp τ ∈ Φ) = (τ ∈ Φ) at htype
    have hmem (τ : E →ₐ[ℚ] L) : σ.toAlgHom.comp τ ∈ Φ ↔ τ ∈ Φ :=
      Iff.of_eq (htype τ)
    have hselected (τ : E →ₐ[ℚ] L) (hτ : τ ∈ Φ) : q (σ.toAlgHom.comp τ) = q τ := by
      simpa only [reducedSignature, if_pos hτ, if_pos ((hmem τ).2 hτ)] using hreduced τ
    change ∀ τ, signature Φ n q (σ.toAlgHom.comp τ) = signature Φ n q τ
    intro τ
    by_cases hτ : τ ∈ Φ
    · simpa only [signature, if_pos hτ, if_pos ((hmem τ).2 hτ)] using hselected τ hτ
    · have hconj : τ.comp c.toAlgHom ∈ Φ := by
        by_contra h
        exact hτ ((hpair τ).2 h)
      have hqσ : q (σ.toAlgHom.comp τ) = q τ := by
        simpa only [← AlgHom.comp_assoc, hq] using hselected (τ.comp c.toAlgHom) hconj
      have hσnot : σ.toAlgHom.comp τ ∉ Φ := fun h => hτ ((hmem τ).1 h)
      simp only [signature, if_neg hτ, if_neg hσnot, hqσ]
  refine (IntermediateField.fixedField_le hstabilizer).trans_eq ?_
  apply IsGalois.fixedField_eq_iff_fixingSubgroup_eq.mpr
  rw [IntermediateField.fixingSubgroup_sup, IntermediateField.fixingSubgroup_fixedField,
    IntermediateField.fixingSubgroup_fixedField]
