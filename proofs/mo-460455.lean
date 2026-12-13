import OMAStatements.S_mo_460455

theorem OMA.solution : type_of% @OMA.S_mo_460455.main := by
  constructor
  · intro A _ _ u a
    ext z
    have h : algebraMap ℂ A z - ↑u * a * ↑u⁻¹ =
        ↑u * (algebraMap ℂ A z - a) * ↑u⁻¹ := by
      rw [mul_sub, sub_mul, ← Algebra.commutes z (u : A),
        mul_assoc (algebraMap ℂ A z), Units.mul_inv, mul_one]
    rw [spectrum.mem_iff, spectrum.mem_iff, h, (u⁻¹).isUnit.mul_right_iff,
      u.isUnit.mul_left_iff]
  · intro H _ _ u J
    exact ⟨(J.trans u).trans (J.trans u), fun _ => rfl⟩
