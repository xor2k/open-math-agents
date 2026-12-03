import OMAStatements.S_mo_218665

open OMA.S_mo_218665

theorem OMA.solution : type_of% @OMA.S_mo_218665.main := by
  intro a b ha hb
  have hsum (f : Fin 3 → ℝ) : (∑ j : Fin 3, f j) = f 0 + (f 1 + f 2) := by
    simp [Fin.sum_univ_succ] <;> rfl
  have hentry : (L a b * L a b) 0 2 = a * b := by
    rw [Matrix.mul_apply, hsum]
    change a * 0 + ((-a) * (-b) + 0 * b) = a * b
    ring
  refine ⟨hentry, hentry.symm ▸ mul_pos ha hb, ?_⟩
  intro i
  rw [hsum]
  fin_cases i
  · change a + (-a + 0) = 0
    ring
  · change -a + ((a + b) + -b) = 0
    ring
  · change 0 + (-b + b) = 0
    ring
