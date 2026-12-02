import OMAStatements.S_arxiv_2010_02981

open MeasureTheory Set OMA.S_arxiv_2010_02981

private theorem beta_integral_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in Ioo (0 : ℝ) 1, x ^ (a - 1) * (1 - x) ^ (b - 1)) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  apply Complex.ofReal_injective
  calc
    _ = ∫ x in Ioo (0 : ℝ) 1, (↑(x ^ (a - 1) * (1 - x) ^ (b - 1)) : ℂ) :=
      (integral_ofReal (𝕜 := ℂ)).symm
    _ = Complex.betaIntegral (a : ℂ) (b : ℂ) := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
        Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le), Complex.ofReal_sub, Complex.ofReal_one]
    _ = _ := by
      rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using ha) (by simpa using hb),
        ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
        Complex.ofReal_div, Complex.ofReal_mul]

private theorem radial_moment (d : ℕ) {γ : ℝ} (hd : 0 < d) (hγ : 0 ≤ γ) :
    (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * negativeMoment γ (r ^ 2)) =
      (1 / 2) * (Real.Gamma ((d : ℝ) / 2) * Real.Gamma (γ + 1) /
        Real.Gamma ((d : ℝ) / 2 + (γ + 1))) := by
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  calc
    _ = ∫ x in Ioi (0 : ℝ), (1 / 2) * (x ^ ((d : ℝ) / 2 - 1) * negativeMoment γ x) := by
      rw [← integral_comp_rpow_Ioi_of_pos
        (g := fun r : ℝ ↦ r ^ (d - 1) * negativeMoment γ (r ^ 2))
        (p := 1 / 2) (by norm_num)]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx' : 0 < x := hx
      have hsquare : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
        rw [← Real.rpow_mul_natCast hx'.le]
        norm_num
      rw [smul_eq_mul, hsquare, ← Real.rpow_mul_natCast hx'.le, hcast,
        mul_assoc, ← mul_assoc (x ^ _) (x ^ _), ← Real.rpow_add hx',
        show 1 / 2 - 1 + 1 / 2 * ((d : ℝ) - 1) = (d : ℝ) / 2 - 1 by ring]
    _ = (1 / 2) * (∫ x in Ioo (0 : ℝ) 1, x ^ ((d : ℝ) / 2 - 1) * (1 - x) ^ γ) := by
      rw [integral_const_mul]
      congr 1
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        Ioo_subset_Ioi_self]
      · exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
          simp only [negativeMoment, if_pos hx.2]
      · intro x hx
        have h : ¬ x < 1 := fun h ↦ hx.2 ⟨hx.1, h⟩
        simp [negativeMoment, h]
    _ = _ := by
      have h := beta_integral_real (a := (d : ℝ) / 2) (b := γ + 1)
        (by positivity) (by positivity)
      rw [add_sub_cancel_right] at h
      rw [h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_02981.main := by
  intro d γ hd hγ _ _
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdim : 0 < (d : ℝ) / 2 := by positivity
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) =
      Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [Measure.real, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (div_nonneg (by positivity)
      (Real.Gamma_pos_of_pos (by positivity)).le), Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast Real.pi_nonneg,
      show 1 / 2 * (d : ℝ) = (d : ℝ) / 2 by ring]
  have hpi : Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  rw [integral_fun_norm_addHaar volume (fun r : ℝ ↦ negativeMoment γ (r ^ 2)),
    finrank_euclideanSpace_fin, nsmul_eq_mul, hball]
  simp only [smul_eq_mul]
  rw [radial_moment d hd hγ, Real.Gamma_add_one hdim.ne', mul_pow, hpi,
    show (d : ℝ) / 2 + (γ + 1) = γ + (d : ℝ) / 2 + 1 by ring]
  have hg₁ := (Real.Gamma_pos_of_pos hdim).ne'
  have hg₂ : Real.Gamma (γ + (d : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [Real.pi_pos.ne', Real.rpow_pos_of_pos Real.pi_pos, hdim.ne']
