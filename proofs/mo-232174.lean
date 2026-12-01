import OMAStatements.S_mo_232174

open OMA.S_mo_232174

private theorem root_table : roots =
    {(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2),
      (-1, 0), (0, -1), (-1, -1), (-2, -1), (-3, -1), (-3, -2)} := by
  decide

private theorem mem_cubic_string (a : ℤ) : (a, 1) ∈ roots ↔ 0 ≤ a ∧ a ≤ 3 := by
  simp [root_table, Prod.mk.injEq]
  omega

private theorem mem_singleton_string (a : ℤ) : (a, -2) ∈ roots ↔ a = -3 := by
  simp [root_table, Prod.mk.injEq]

private theorem coord_bijective : Function.Bijective coord := by
  let inv : W → W := fun (x, y) => (2 * x + y, x + y)
  have left : Function.LeftInverse inv coord := by
    rintro ⟨a, b⟩
    simp only [inv, coord, Prod.mk.injEq]
    constructor <;> omega
  have right : Function.RightInverse inv coord := by
    rintro ⟨x, y⟩
    simp only [inv, coord, Prod.mk.injEq]
    constructor <;> omega
  exact ⟨left.injective, right.surjective⟩

private theorem cubic_coefficients (j : Fin 4) (i : ℕ) :
    dualCoeff (j, 1) 1 i = Nat.choose j i ∧
      dualCoeff (j, 1) (-1) i = Nat.choose (3 - j.val) i := by
  by_cases hi : i ≤ 3
  · interval_cases i <;> fin_cases j <;> decide
  · have hj := j.isLt
    have h₁ : j.val < i := by omega
    have h₂ : 3 - j.val < i := by omega
    rw [Nat.choose_eq_zero_of_lt h₁, Nat.choose_eq_zero_of_lt h₂]
    have hlo : ¬ (0 ≤ (j.val : ℤ) - 1 * (i : ℤ) ∧ (j.val : ℤ) - 1 * (i : ℤ) ≤ 3) := by
      omega
    have hhi : ¬ (0 ≤ (j.val : ℤ) - (-1) * (i : ℤ) ∧
        (j.val : ℤ) - (-1) * (i : ℤ) ≤ 3) := by omega
    simp only [dualCoeff, mem_cubic_string, if_neg hlo, if_neg hhi, and_self]

private theorem singleton_coefficients (i : ℕ) (hi : 0 < i) :
    dualCoeff (-3, -2) 1 i = 0 ∧ dualCoeff (-3, -2) (-1) i = 0 := by
  have hlo : (-3 : ℤ) - 1 * (i : ℤ) ≠ -3 := by omega
  have hhi : (-3 : ℤ) - (-1) * (i : ℤ) ≠ -3 := by omega
  simp only [dualCoeff, mem_singleton_string, if_neg hlo, if_neg hhi, and_self]

theorem OMA.solution : type_of% @OMA.S_mo_232174.main := by
  refine ⟨coord_bijective, ?_, by decide, by decide, ?_, by decide,
    cubic_coefficients, singleton_coefficients⟩
  · intro v
    dsimp [pairing, coord]
    omega
  · intro j
    rfl
