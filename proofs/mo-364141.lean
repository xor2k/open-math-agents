import OMAStatements.S_mo_364141

open OMA.S_mo_364141

theorem OMA.solution : type_of% @OMA.S_mo_364141.main := by
  intro C h
  have hsingle : (∫ r : ℝ in 0..1, r) = 1 / 2 := by
    rw [integral_id]
    norm_num
  have hintegrand :
      (fun x : ℝ => (∫ r : ℝ in 0..x, r) ^ 2 / x) =
        (fun x : ℝ => x ^ 3 / 4) := by
    funext x
    rw [integral_id]
    by_cases hx : x = 0
    · norm_num [hx]
    · field_simp [hx] <;> ring
  have houter :
      (∫ x : ℝ in 0..1, (∫ r : ℝ in 0..x, r) ^ 2 / x) = 1 / 16 := by
    rw [hintegrand, intervalIntegral.integral_div, integral_pow]
    norm_num
  rw [houter, hsingle] at h
  linarith
