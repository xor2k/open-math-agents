import OMAStatements.S_mo_236100

open OMA.S_mo_236100

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_236100.main) := by
  intro h
  obtain ⟨e⟩ := h (fun _ => 2) (fun s => s + 1)
    contDiff_const.contDiffOn (fun _ _ => by norm_num) (fun s _ => by
      simpa using (hasDerivAt_id' s).add_const (1 : ℝ))
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum invAlg) := inferInstance
  refine Quotient.inductionOn (e.symm p) ?_
  intro z
  have hz : Complex.normSq (z.val : ℂ) + 1 = 0 := z.property
  linarith [Complex.normSq_nonneg (z.val : ℂ)]
