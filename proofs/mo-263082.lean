import OMAStatements.S_mo_263082

open OMA.S_mo_263082

theorem OMA.solution : type_of% @OMA.S_mo_263082.main := by
  constructor
  · intro M E supp A Ω Ω' c hΩ hc hadm hbound
    let energies (B : Set ℂ) : Set ℝ :=
      {e | ∃ μ₁ μ₂ : M, supp μ₁ ⊆ A ∧ supp μ₂ ⊆ B ∧ e = E μ₁ μ₂}
    have hsub : energies Ω'ᶜ ⊆ energies Ωᶜ := by
      rintro e ⟨μ₁, μ₂, h₁, h₂, rfl⟩
      exact ⟨μ₁, μ₂, h₁, h₂.trans (Set.compl_subset_compl.mpr hΩ), rfl⟩
    have hne : (energies Ω'ᶜ).Nonempty := by
      obtain ⟨μ₁, μ₂, h₁, h₂⟩ := hadm
      exact ⟨E μ₁ μ₂, μ₁, μ₂, h₁, h₂, rfl⟩
    have hlower : c ∈ lowerBounds (energies Ωᶜ) := by
      rintro e ⟨μ₁, μ₂, h₁, h₂, rfl⟩
      exact hbound μ₁ μ₂ h₁ h₂
    have hle : sInf (energies Ωᶜ) ≤ sInf (energies Ω'ᶜ) :=
      csInf_le_csInf ⟨c, hlower⟩ hne hsub
    have hpos : 0 < sInf (energies Ωᶜ) :=
      hc.trans_le (le_csInf (hne.mono hsub) hlower)
    refine ⟨hle, inv_anti₀ hpos hle, Real.exp_le_exp.mpr ?_⟩
    simpa [condenserCap, condenserEnergy, div_eq_mul_inv, energies] using
      neg_le_neg hle
  · intro n a b f z w M_A m_Ω M_f δ hA hm hw hf hδ hz
    rw [norm_mul, Complex.norm_div, Complex.norm_div, mul_comm (M_f / δ)]
    exact mul_le_mul
      ((div_le_div_of_nonneg_right hA (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left ((norm_nonneg _).trans hA) hm hw))
      ((div_le_div_of_nonneg_right hf (norm_nonneg _)).trans
        (div_le_div_of_nonneg_left ((norm_nonneg _).trans hf) hδ hz))
      (div_nonneg (norm_nonneg _) (norm_nonneg _))
      (div_nonneg ((norm_nonneg _).trans hA) hm.le)
