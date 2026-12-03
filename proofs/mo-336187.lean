import OMAStatements.S_mo_336187

open OMA.S_mo_336187

theorem OMA.solution : type_of% @OMA.S_mo_336187.main := by
  intro M
  dsimp only
  constructor
  · rintro ⟨hsym, hinv⟩
    have h01 : M 0 1 = 0 := by
      simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using
        (hinv (![1, 0] : Fin 2 → ℂ) ![1, 0] ![0, 1]).symm
    have hsym01 : M 0 1 = M 1 0 := by
      simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using
        hsym (![1, 0] : Fin 2 → ℂ) ![0, 1]
    have h11 : M 1 1 = 0 := by
      simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using
        hinv (![1, 0] : Fin 2 → ℂ) ![0, 1] ![0, 1]
    exact ⟨h01, hsym01.symm.trans h01, h11⟩
  · rintro ⟨h01, h10, h11⟩
    constructor
    · intro u v
      simp only [h01, h10, h11, mul_zero, zero_mul, add_zero]
      ring
    · intro u v w
      simp [h01, h10, h11, Matrix.cons_val_zero]
