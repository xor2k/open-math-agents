import OMAStatements.S_mo_425858

theorem OMA.solution : type_of% @OMA.S_mo_425858.main := by
  constructor
  · let f : ℤ → ℤ × ℤ × ℤ := fun n =>
      (2 * n ^ 2 + 2 * n + 1, 2 * n + 1, 2 * n ^ 2 + 2 * n + 2)
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (f := f) ?_)
    · rintro _ ⟨n, rfl⟩
      change (2 * n ^ 2 + 2 * n + 2) ^ 2 -
        (2 * n ^ 2 + 2 * n + 1) ^ 2 - (2 * n + 1) ^ 2 = 2
      ring
    · intro m n h
      have hy : 2 * m + 1 = 2 * n + 1 :=
        congrArg (fun v : ℤ × ℤ × ℤ => v.2.1) h
      omega
  · rintro ⟨x, y, z, hx, hy, hz, heq⟩
    have hxy : 1 ≤ x * y := one_le_mul_of_one_le_of_one_le (by omega) (by omega)
    have hsq : (x + y) ^ 2 < z ^ 2 :=
      (sq_lt_sq₀ (by omega) (by omega)).2 hz
    nlinarith only [hxy, hsq, heq]
