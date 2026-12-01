import OMAStatements.S_mo_198314

open MeasureTheory OMA.S_mo_198314

theorem OMA.solution : type_of% @OMA.S_mo_198314.main := by
  intro u v p q hu hv h_nonneg hu_mass hv_mass hu_zero hv_zero hp hp_le hq hq_le
  have h_integrand (x y : ℝ) :
      f u v p q x * g u v p q x y =
        (q / (p + q) * ((1 - p) * u y + p * v y)) * u x +
        (p / (p + q) * (q * u y + (1 - q) * v y)) * v x := by
    by_cases hx : x < 0
    · simp only [f, g, if_pos hx, hv_zero x hx]
      ring
    · simp only [f, g, if_neg hx, hu_zero x (le_of_not_gt hx)]
      ring
  have h_integral (a b : ℝ) : (∫ x, a * u x + b * v x) = a + b := by
    rw [integral_add (hu.const_mul a) (hv.const_mul b), integral_const_mul,
      integral_const_mul, hu_mass, hv_mass, mul_one, mul_one]
  have h_sum : 0 < p + q := add_pos hp hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨huy, hvy⟩ := h_nonneg y
    by_cases hx : x < 0
    · rw [g, if_pos hx]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp_le) huy) (mul_nonneg hp.le hvy)
    · rw [g, if_neg hx]
      exact add_nonneg (mul_nonneg hq.le huy) (mul_nonneg (sub_nonneg.mpr hq_le) hvy)
  · intro x
    by_cases hx : x < 0
    · simp only [g, if_pos hx]
      rw [h_integral]
      ring
    · simp only [g, if_neg hx]
      rw [h_integral]
      ring
  · intro x
    exact add_nonneg (mul_nonneg (div_nonneg hq.le h_sum.le) (h_nonneg x).1)
      (mul_nonneg (div_nonneg hp.le h_sum.le) (h_nonneg x).2)
  · unfold f
    rw [h_integral, ← add_div, add_comm q p, div_self h_sum.ne']
  · intro y
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x => h_integrand x y), h_integral]
    unfold f
    field_simp [h_sum.ne']
    ring
