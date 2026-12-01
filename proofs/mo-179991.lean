import OMAStatements.S_mo_179991

open OMA.S_mo_179991

/-- Regrouping three probabilities preserves the sum of their powers. -/
private theorem powerSum_group (q x y : ℝ) (hx : x < 1) (hy : 0 ≤ y)
    (hxy : x + y ≤ 1) :
    powerSum q x + (1 - x) ^ q * (powerSum q (y / (1 - x)) - 1) =
      x ^ q + y ^ q + (1 - x - y) ^ q := by
  have hmass : 0 < 1 - x := sub_pos.mpr hx
  have hrest : 0 ≤ 1 - x - y := by linarith
  have hcompl : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by
    rw [sub_div, div_self hmass.ne']
  have hpow : (1 - x) ^ q ≠ 0 := (Real.rpow_pos_of_pos hmass q).ne'
  unfold powerSum
  rw [hcompl, Real.div_rpow hy hmass.le, Real.div_rpow hrest hmass.le]
  rw [mul_sub, mul_add, mul_one, mul_div_cancel₀ _ hpow, mul_div_cancel₀ _ hpow]
  ring

private theorem exp_renyi_eq_powerSum (q z : ℝ) (hq : 1 - q ≠ 0)
    (hz : 0 ≤ z) (hz₁ : z ≤ 1) :
    Real.exp ((1 - q) * renyi q z) = powerSum q z := by
  unfold renyi
  rw [mul_div_cancel₀ _ hq, Real.exp_log]
  unfold powerSum
  by_cases hz' : 0 < z
  · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hz' q)
      (Real.rpow_nonneg (sub_nonneg.mpr hz₁) q)
  · have hcompl : 0 < 1 - z := by linarith
    exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg hz q) (Real.rpow_pos_of_pos hcompl q)

theorem OMA.solution : type_of% @OMA.S_mo_179991.main := by
  intro q hq
  have hden : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  refine ⟨?_, ?_, ?_⟩
  · intro p r hp hr
    unfold qInformation
    rw [Real.mul_rpow hp.le hr.le]
    field_simp [hden]
    ring
  · intro x hx hx₁
    have weighted (p : ℝ) (hp : 0 < p) : p * p ^ (q - 1) = p ^ q := by
      rw [mul_comm, ← Real.rpow_add_one hp.ne', sub_add_cancel]
    unfold tsallis qInformation powerSum
    simp only [mul_div_assoc', ← add_div, mul_sub, mul_one,
      weighted x hx, weighted (1 - x) (sub_pos.mpr hx₁)]
    congr 1
    ring
  · intro x y hx hx₁ hy hy₁ hxy _
    have grouped :
        powerSum q x + (1 - x) ^ q * (powerSum q (y / (1 - x)) - 1) =
          powerSum q y + (1 - y) ^ q * (powerSum q (x / (1 - y)) - 1) := by
      rw [powerSum_group q x y hx₁ hy hxy,
        powerSum_group q y x hy₁ hx (by simpa only [add_comm] using hxy)]
      rw [show 1 - y - x = 1 - x - y by ring, add_comm (y ^ q) (x ^ q)]
    constructor
    · unfold tsallis
      linear_combination grouped / (1 - q)
    · have hxy₁ : y / (1 - x) ≤ 1 := (div_le_one (sub_pos.mpr hx₁)).mpr (by linarith)
      have hyx₁ : x / (1 - y) ≤ 1 := (div_le_one (sub_pos.mpr hy₁)).mpr (by linarith)
      rw [exp_renyi_eq_powerSum q x hden hx hx₁.le,
        exp_renyi_eq_powerSum q y hden hy hy₁.le,
        exp_renyi_eq_powerSum q _ hden (div_nonneg hy (sub_nonneg.mpr hx₁.le)) hxy₁,
        exp_renyi_eq_powerSum q _ hden (div_nonneg hx (sub_nonneg.mpr hy₁.le)) hyx₁]
      exact grouped
