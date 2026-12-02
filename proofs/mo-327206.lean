import OMAStatements.S_mo_327206

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_327206.main := by
  intro X _ μ _ S f hf hrange hbinary
  let h : X → ℝ := fun x => 2 * f x - 1
  have hh : Integrable h μ := by
    refine (integrable_const (1 : ℝ)).mono ?_ ?_
    · exact (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable f)).sub
        aestronglyMeasurable_const
    · filter_upwards [hbinary] with x hx
      rcases hx with hx | hx <;> norm_num [h, hx]
  have integrable_mul_weight (u : Lp ℝ 2 μ) (hu : u ∈ S) :
      Integrable (fun x => u x * h x) μ := by
    refine hh.bdd_mul (c := 1) (Lp.aestronglyMeasurable u) ?_
    filter_upwards [hrange u hu] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  refine ⟨h, hh, ?_⟩
  intro g hg hne
  have hle : (fun x => g x * h x) ≤ᵐ[μ] (fun x => f x * h x) := by
    filter_upwards [hbinary, hrange g hg] with x hfx hgx
    rcases hfx with hfx | hfx <;> norm_num [h, hfx] <;> linarith [hgx.1, hgx.2]
  have hg_int := integrable_mul_weight g hg
  have hf_int := integrable_mul_weight f hf
  refine lt_of_le_of_ne (integral_mono_ae hg_int hf_int hle) ?_
  intro heq
  have hprod := (integral_eq_iff_of_ae_le hg_int hf_int hle).mp heq
  apply hne (Lp.ext ?_)
  filter_upwards [hprod, hbinary] with x hx hfx
  have hnonzero : h x ≠ 0 := by
    rcases hfx with hfx | hfx <;> norm_num [h, hfx]
  exact mul_right_cancel₀ hnonzero hx
