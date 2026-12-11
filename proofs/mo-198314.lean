import OMAStatements.S_mo_198314

open MeasureTheory OMA.S_mo_198314

theorem OMA.solution : type_of% @OMA.S_mo_198314.main := by
  intro u v p q hu hv huv hiu hiv hu0 hv0 hp0 hp1 hq0 hq1
  have hpq0 : 0 < p + q := add_pos hp0 hq0
  have hpq_ne : p + q ≠ 0 := ne_of_gt hpq0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨hu_nonneg, hv_nonneg⟩ := huv y
    dsimp [g]
    split_ifs
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hu_nonneg) (mul_nonneg hp0.le hv_nonneg)
    · exact add_nonneg (mul_nonneg hq0.le hu_nonneg) (mul_nonneg (sub_nonneg.mpr hq1) hv_nonneg)
  · intro x
    dsimp [g]
    split_ifs
    · rw [integral_add (hu.const_mul _) (hv.const_mul _),
        integral_const_mul, integral_const_mul, hiu, hiv]
      ring
    · rw [integral_add (hu.const_mul _) (hv.const_mul _),
        integral_const_mul, integral_const_mul, hiu, hiv]
      ring
  · intro x
    obtain ⟨hu_nonneg, hv_nonneg⟩ := huv x
    dsimp [f]
    exact add_nonneg
      (mul_nonneg (div_nonneg hq0.le hpq0.le) hu_nonneg)
      (mul_nonneg (div_nonneg hp0.le hpq0.le) hv_nonneg)
  · dsimp [f]
    rw [integral_add (hu.const_mul _) (hv.const_mul _),
      integral_const_mul, integral_const_mul, hiu, hiv]
    field_simp
    ring
  · intro y
    let c1 : ℝ := (q / (p + q)) * ((1 - p) * u y + p * v y)
    let c2 : ℝ := (p / (p + q)) * (q * u y + (1 - q) * v y)
    have hfun : (fun x => f u v p q x * g u v p q x y) = (fun x => u x * c1 + v x * c2) := by
      ext x
      dsimp [f, g, c1, c2]
      by_cases hx : x < 0
      · rw [if_pos hx, hv0 x hx]
        ring
      · rw [if_neg hx, hu0 x (le_of_not_gt hx)]
        ring
    rw [hfun, integral_add (hu.mul_const c1) (hv.mul_const c2),
      integral_mul_const, integral_mul_const, hiu, hiv]
    dsimp [f, c1, c2]
    field_simp
    ring
