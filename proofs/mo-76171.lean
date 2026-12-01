import OMAStatements.S_mo_76171

open MeasureTheory Set OMA.S_mo_76171

theorem OMA.solution : type_of% @OMA.S_mo_76171.main := by
  intro Ω _ μ _ n a b F _ _ _ h
  have hflux : ∀ᵐ ω ∂μ, flux (a ω) (b ω) (F ω) = divVolume (a ω) (b ω) (F ω) := by
    filter_upwards [h] with ω ⟨hab, hd, hi⟩
    exact (integral_divergence_of_hasFDerivAt_off_countable (a ω) (b ω) hab
      (F ω) (fderiv ℝ (F ω)) ∅ Set.countable_empty hd.continuous.continuousOn
      (fun x _ => (hd x).hasFDerivAt) hi).symm
  refine ⟨hflux, fun p _ => integral_congr_ae ?_⟩
  exact hflux.mono fun ω hω => congrArg (fun t : ℝ => t ^ p) hω
