import OMAStatements.S_mo_481899

open MeasureTheory Set

namespace OMA.Mo481899

private theorem hinge_integral {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∫ x in Icc (0 : ℝ) 1, (max (x - a) 0)^2) = (1 - a)^3 / 3 := by
  let f : ℝ → ℝ := fun x => (max (x - a) 0)^2
  have hf : Continuous f := ((continuous_id.sub continuous_const).max continuous_const).pow 2
  change (∫ x in Icc (0 : ℝ) 1, f x) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a 1)]
  have hleft : (∫ x in (0 : ℝ)..a, f x) = 0 := by
    calc
      _ = ∫ x in (0 : ℝ)..a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ha]
        intro x hx
        simp [f, max_eq_right (sub_nonpos.mpr hx.2)]
      _ = 0 := by simp
  rw [hleft, zero_add]
  calc
    (∫ x in a..1, f x) = ∫ x in a..1, (x - a)^2 := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ha']
      intro x hx
      simp [f, max_eq_left (sub_nonneg.mpr hx.1)]
    _ = ∫ x in a - a..1 - a, x^2 :=
      intervalIntegral.integral_comp_sub_right (f := fun x : ℝ => x^2) a
    _ = _ := by rw [sub_self, integral_pow]; norm_num

end OMA.Mo481899

theorem OMA.solution : type_of% @OMA.S_mo_481899.main := by
  intro C hC
  let d : ℝ := 1 / (C + 1)
  have hd : 0 < d := one_div_pos.mpr (by linarith)
  have hd' : d < 1 := (div_lt_iff₀ (by linarith : 0 < C + 1)).2 (by linarith)
  let a : ℝ := 1 - d
  have ha : 0 < a := sub_pos.mpr hd'
  have ha' : a < 1 := sub_lt_self _ hd
  have had : 1 - a = d := by dsimp [a]; ring
  let φ : ℝ → ℝ := fun x => max (x - a) 0
  let k : ℝ := 3 / d^2
  have hφ : Continuous φ := (continuous_id.sub continuous_const).max continuous_const
  have hnonneg (x : ℝ) : 0 ≤ φ x := le_max_right _ _
  have hLp : MemLp φ 2 (volume.restrict (Icc 0 1)) := by
    refine MemLp.of_bound hφ.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))] with x hx
    have hx' : x ≤ 1 := hx.2
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg x)]
    exact max_le (by linarith) zero_le_one
  have hI : (∫ x in Icc (0 : ℝ) 1, (φ x)^2) = d^3 / 3 := by
    simpa only [φ, had] using OMA.Mo481899.hinge_integral ha.le ha'.le
  refine ⟨a, φ, k • φ, ha, ha', fun _ => rfl, hφ, hnonneg, hLp, ?_, ?_, ?_, ?_⟩
  · rw [hI]
    positivity
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton _))
  · change (∫ x in Icc (0 : ℝ) 1, φ x * (k * φ x)) = φ 1
    have heq (x : ℝ) : φ x * (k * φ x) = k * (φ x)^2 := by ring
    simp_rw [heq, integral_const_mul, hI]
    change k * (d^3 / 3) = max (1 - a) 0
    rw [had, max_eq_left hd.le]
    dsimp [k]
    field_simp
  · change C < ∫ x in Icc (0 : ℝ) 1, (k * φ x)^2
    simp_rw [mul_pow, integral_const_mul, hI]
    have hnorm : k^2 * (d^3 / 3) = 3 / d := by
      dsimp [k]
      field_simp
    rw [hnorm]
    have hval : 3 / d = 3 * (C + 1) := by simp [d]
    rw [hval]
    linarith
