import OMAStatements.S_mo_286840

open OMA.S_mo_286840

theorem OMA.solution : type_of% @OMA.S_mo_286840.main := by
  intro p a₁ a₂ b₁ b₂ hp hp₁
  have hq : 0 < 1 - p := sub_pos.mpr hp₁
  have ha : (a₁ - 1) + (b₂ - 1) = a₁ + b₂ - 2 := by ring
  have hb : (b₁ - 1) + (a₂ - 1) = b₁ + a₂ - 2 := by ring
  have hpa : Real.rpow p ((a₁ - 1) + (b₂ - 1)) =
      Real.rpow p (a₁ - 1) * Real.rpow p (b₂ - 1) :=
    Real.rpow_add hp (a₁ - 1) (b₂ - 1)
  have hqb : Real.rpow (1 - p) ((b₁ - 1) + (a₂ - 1)) =
      Real.rpow (1 - p) (b₁ - 1) * Real.rpow (1 - p) (a₂ - 1) :=
    Real.rpow_add hq (b₁ - 1) (a₂ - 1)
  rw [← ha, ← hb, hpa, hqb]
  ac_rfl
