import OMAStatements.S_mo_255393
open OMA.S_mo_255393
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_255393.main := by
  intro Y L
  have hnorm (t : ℝ) (ht : 0 < t) :
      ‖integrand Y L t‖ = t ^ (-2 : ℝ) := by
    rw [integrand, Complex.norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
      Complex.norm_div, norm_one, Complex.norm_pow, Complex.norm_of_nonneg ht.le,
      Real.rpow_neg ht.le, Real.rpow_ofNat, one_div]
  refine ⟨hnorm, ?_⟩
  intro h
  have hnormInt : IntegrableOn (fun t : ℝ => ‖integrand Y L t‖)
      (Set.Ioo (0 : ℝ) 1) :=
    Integrable.norm h
  have heq : Set.EqOn (fun t : ℝ => ‖integrand Y L t‖)
      (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    exact hnorm t (Set.mem_Ioo.mp ht).1
  have hp := (integrableOn_congr_fun heq measurableSet_Ioo).mp hnormInt
  have hlt : (-1 : ℝ) < -2 :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (-2 : ℝ))
      (show (0 : ℝ) < 1 from zero_lt_one)).mp hp
  norm_num at hlt
