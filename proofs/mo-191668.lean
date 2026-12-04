import OMAStatements.S_mo_191668

open OMA.S_mo_191668

theorem OMA.solution : type_of% @OMA.S_mo_191668.main := by
  intro G _ _ hleft hright hnoncomm
  constructor
  · apply Isometry.of_dist_eq
    intro x y
    calc
      dist x⁻¹ y⁻¹ = dist (x * x⁻¹) (x * y⁻¹) :=
        (hleft x x⁻¹ y⁻¹).symm
      _ = dist ((x * x⁻¹) * y) ((x * y⁻¹) * y) :=
        (hright (x * x⁻¹) (x * y⁻¹) y).symm
      _ = dist y x := by simp [mul_assoc]
      _ = dist x y := dist_comm y x
  · rintro ⟨a, b, h⟩
    have hab : a * b = 1 := by simpa using (h 1).symm
    have hb : b = a⁻¹ := by
      simpa [← mul_assoc] using congrArg (fun z => a⁻¹ * z) hab
    subst b
    obtain ⟨x, y, hxy⟩ := hnoncomm
    apply hxy
    have hinv : (x * y)⁻¹ = (y * x)⁻¹ := calc
      (x * y)⁻¹ = a * (x * y) * a⁻¹ := h (x * y)
      _ = (a * x * a⁻¹) * (a * y * a⁻¹) := by simp [mul_assoc]
      _ = x⁻¹ * y⁻¹ := by rw [← h x, ← h y]
      _ = (y * x)⁻¹ := (mul_inv_rev y x).symm
    simpa using congrArg (fun z => z⁻¹) hinv
