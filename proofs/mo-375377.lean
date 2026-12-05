import OMAStatements.S_mo_375377

open OMA.S_mo_375377

theorem OMA.solution : type_of% @OMA.S_mo_375377.main := by
  constructor
  · intro V _ _ _
    exact (Module.bijective_dual_eval ℂ V).2
  · intro h
    letI : Module.IsReflexive ℂ (ℕ →₀ ℂ) :=
      ⟨⟨Module.eval_apply_injective ℂ, h⟩⟩
    letI : FiniteDimensional ℂ (ℕ →₀ ℂ) :=
      Module.instFiniteDimensionalOfIsReflexive ℂ (ℕ →₀ ℂ)
    letI : Finite ℕ := (Finsupp.linearIndependent_single_one ℂ ℕ).finite
    exact not_finite ℕ
