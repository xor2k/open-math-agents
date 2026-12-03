import OMAStatements.S_mo_439826

open OMA.S_mo_439826

theorem OMA.solution : type_of% @OMA.S_mo_439826.main := by
  constructor
  · intro v h₁ h₃ he
    rw [h₁, h₃] at he
    have h : 4 * (v 0 * v 0 - v 2 * v 2) = -2 := by
      calc
        4 * (v 0 * v 0 - v 2 * v 2) =
            2 * (v 0 * (2 * v 0) + v 2 * (-2 * v 2)) := by ring
        _ = -2 := he
    omega
  · intro m hm v h₁ h₃
    constructor
    · apply mul_left_cancel₀ hm
      calc
        m * v 1 = 2 * (m * v 0) := h₁
        _ = m * (2 * v 0) := by ring
    · apply mul_left_cancel₀ hm
      calc
        m * v 3 = -2 * (m * v 2) := h₃
        _ = m * (-2 * v 2) := by ring
