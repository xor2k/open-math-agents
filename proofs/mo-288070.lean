import OMAStatements.S_mo_288070
import Mathlib.Tactic

open LaurentPolynomial OMA.S_mo_288070

theorem OMA.solution : type_of% @OMA.S_mo_288070.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨![![C 1, 0], ![T 1, C (-t)]],
      ![![T (-1), C t], ![C 1, 0]], ?_, ?_, ?_, ?_, ?_⟩
    · intro i j n hn
      fin_cases i <;> fin_cases j <;>
        simp [← single_eq_C, -single_eq_C_mul_T, T, -map_one, -map_neg,
          show (0 : ℤ) ≠ n by omega, show (1 : ℤ) ≠ n by omega]
    · intro i j n hn
      fin_cases i <;> fin_cases j <;>
        simp [← single_eq_C, -single_eq_C_mul_T, T, -map_one, -map_neg,
          show (0 : ℤ) ≠ n by omega, show (-1 : ℤ) ≠ n by omega]
    · exact ⟨-t, neg_ne_zero.mpr ht, by simp⟩
    · exact ⟨-t, neg_ne_zero.mpr ht, by simp⟩
    · apply Matrix.ext
      intro i j
      erw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j
      · change C (1 : ℂ) * T (-1) + 0 * 0 = T (-1)
        rw [map_one, one_mul, zero_mul, add_zero]
      · change C (1 : ℂ) * C t + 0 * T 1 = C t
        rw [map_one, one_mul, zero_mul, add_zero]
      · change T 1 * T (-1) + C (-t) * 0 = C (1 : ℂ)
        rw [mul_zero, add_zero, ← T_add, add_neg_cancel, T_zero, map_one]
      · change T 1 * C t + C (-t) * T 1 = 0
        rw [map_neg, neg_mul, mul_comm, add_neg_cancel]
  · rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, _, h⟩ hn
    simp only [interF2] at hn
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    have bp : 0 < b := by
      by_contra! hle
      have : b = 0 := by omega
      simp [this] at hn
    specialize h (0, 1) (a, b - 1) (by simp [IsEff]) ⟨ha, by dsimp; omega⟩ (by simp)
    simp at h
    exact Prod.ext h.1 (by dsimp; omega)
  · intro φ hp he
    have hb := ((he (0, 1)).mpr (by simp [IsEff])).2
    have h := hp (0, 1) (0, 1)
    generalize φ (0, 1) = x at hb h ⊢
    obtain ⟨a, b⟩ := x
    change 0 ≤ b at hb
    simp only [interF2] at h
    have eq : b * (b - a) = 1 := by nlinarith
    have pos : 0 < b - a := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos hb hn
      omega
    have := mul_le_mul_of_nonneg_left (show 1 ≤ b - a by omega) hb
    have bp : b = 1 := by
      by_contra hn
      have : b = 0 := by omega
      simp [this] at eq
    subst b
    simp at eq
    exact Prod.ext (by dsimp; omega) rfl
  · rintro x ⟨ha, hb⟩
    exact add_nonneg (mul_nonneg ha hb) (mul_nonneg hb ha)
