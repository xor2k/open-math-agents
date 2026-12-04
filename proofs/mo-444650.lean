import OMAStatements.S_mo_444650

open OMA.S_mo_444650

theorem OMA.solution : type_of% @OMA.S_mo_444650.main := by
  intro v _ a b
  let x : Fin 4 → ℂ := fun i => PowerSeries.constantCoeff (v i)
  let y : Fin 4 → ℂ := fun i =>
    a * PowerSeries.constantCoeff (PowerSeries.derivative ℂ (v i)) +
      b * PowerSeries.constantCoeff
        (PowerSeries.derivative ℂ (PowerSeries.derivative ℂ (v i)))
  have h (i j : Fin 4) : tangentLift v a b i j = x i * y j - x j * y i := by
    simp only [tangentLift, gaussLift, x, y, map_sub, map_mul, map_add,
      Derivation.leibniz, smul_eq_mul]
    ring
  simp only [kleinForm, h]
  ring
