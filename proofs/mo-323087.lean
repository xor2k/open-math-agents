import OMAStatements.S_mo_323087

/- Jason Starr's Nullstellensatz argument identifies the common kernel of
evaluation on the complex points with the zero ideal of the reduced coordinate ring. -/
theorem OMA.solution : type_of% @OMA.S_mo_323087.main := by
  intro σ _ I hI p hp
  have hvan : p ∈ MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ I) :=
    MvPolynomial.mem_vanishingIdeal_iff.mpr hp
  rwa [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hI.radical] at hvan
