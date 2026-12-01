import OMAStatements.S_mo_378330

theorem OMA.solution : type_of% @OMA.S_mo_378330.main := by
  intro a b C u hu
  constructor
  · intro h
    exact ⟨fun t => ∫ s in a..t, u s, intervalIntegral.integral_same, h,
      fun t => (hu.integral_hasStrictDerivAt a t).hasDerivAt⟩
  · rintro ⟨z, hza, hzb, hz⟩
    calc
      (∫ t in a..b, u t) = z b - z a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hz t)
          (hu.intervalIntegrable a b)
      _ = C := by rw [hzb, hza, sub_zero]
