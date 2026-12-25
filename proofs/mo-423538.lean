import OMAStatements.S_mo_423538

/-
Source: https://mathoverflow.net/questions/423538
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)
-/

open OMA.S_mo_423538

theorem OMA.solution : type_of% @OMA.S_mo_423538.main := by
  intro K _ i x y hi hy hy0 hne
  have hi4 : i ^ 4 = 1 := by linear_combination (i ^ 2 - 1) * hi
  have h4 : (1 + i) ^ 4 = -4 := by linear_combination (i ^ 2 + 4 * i + 5) * hi
  have h2 : (1 + i) ^ 2 = 2 * i := by linear_combination hi
  have hx : x ^ 4 = 1 - y ^ 2 := by linear_combination hy
  have e1 : ((1 + i) * x / y) ^ 4 = -4 * x ^ 4 / y ^ 4 := by
    rw [div_pow, mul_pow, h4]
  have e2 : (2 * x * y / (1 + x ^ 4)) ^ 4 = 16 * x ^ 4 * y ^ 4 / (1 + x ^ 4) ^ 4 := by
    rw [div_pow, mul_pow, mul_pow]; norm_num
  have e3 : (1 + i) * ((1 + i) * x / y) / ((1 + x ^ 4) / y ^ 2) =
      (1 + i) ^ 2 * (x * y / (1 + x ^ 4)) := by
    field_simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, hi4, one_mul]; exact hy
  · rw [e1, hx]
    field_simp
    ring
  · rw [e3, h2]; ring
  · rw [e1, hx]
    rw [hx] at hne
    field_simp
    ring
  · rw [e2, hx]
    rw [hx] at hne
    field_simp
    ring
