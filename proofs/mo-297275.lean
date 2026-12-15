import OMAStatements.S_mo_297275

open OMA.S_mo_297275

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297275.main) := by
  intro h
  have h1 : CrossesOnce (n := 1) [(0, true)] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [crossedPairs]
  have h2 := h 1 [(0, true)] h1
  let φ : Braid 1 →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun (_ : Fin 1) => Multiplicative.ofAdd (1 : ℤ)) (by
      rintro r (_ | _)
      · omega
      · omega)
  have h3 := congrArg φ h2
  simp [φ, braidOf] at h3
