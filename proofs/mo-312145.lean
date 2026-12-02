import OMAStatements.S_mo_312145

theorem OMA.solution : type_of% @OMA.S_mo_312145.main := by
  intro A _ _
  let f : PowerSeries A := PowerSeries.mk (fun _ => 1)
  refine ⟨f, ⟨1 - Polynomial.X, ?_⟩, ?_⟩
  · rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, mul_sub, mul_one]
    have shift (n : ℕ) : PowerSeries.coeff (n + 1) (f * PowerSeries.X) =
        PowerSeries.coeff n f := by
      simpa only [pow_one] using PowerSeries.coeff_mul_X_pow f 1 n
    apply PowerSeries.ext
    intro n
    cases n with
    | zero => simp [f]
    | succ n => simp [shift n, f, PowerSeries.coeff_one]
  · intro h
    exact not_isNilpotent_one (by simpa [f] using h 1 le_rfl)
