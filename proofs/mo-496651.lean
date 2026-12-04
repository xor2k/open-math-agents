import OMAStatements.S_mo_496651

open OMA.S_mo_496651
open MeasureTheory Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_496651.main := by
  intro ⟨g, hg, he⟩
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hg₁ : Integrable g μ := hg.integrable (by norm_num)
  have hmem : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Integrable (fun x => min x t * g x) μ := by
    refine hg₁.bdd_mul (c := 1) (continuous_id.min continuous_const).aestronglyMeasurable ?_
    filter_upwards [hmem] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx.1 ht.1)]
    exact (min_le_left x t).trans hx.2
  have hI (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (∫ x, min x t * g x ∂μ) = t := he t ht
  let t (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have ht (n : ℕ) : t n ∈ Icc (0 : ℝ) 1 := by
    have hu : 1 / ((n : ℝ) + 1) ≤ 1 := by
      exact div_le_one_of_le₀ (by norm_num) (by positivity)
    exact ⟨sub_nonneg.mpr hu, sub_le_self _ (hpos n).le⟩
  have hlt (n : ℕ) : t n < 1 := sub_lt_self _ (hpos n)
  have htlim : Tendsto t atTop (𝓝 1) := by
    simpa [t] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  let F (n : ℕ) (x : ℝ) : ℝ :=
    (1 - t n)⁻¹ * (min x 1 * g x - min x (t n) * g x)
  have hF (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    have h := (hm 1 (by simp)).sub (hm (t n) (ht n))
    exact (h.const_mul _).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ ‖g x‖ := by
    filter_upwards with x
    have hd : 0 < 1 - t n := sub_pos.mpr (hlt n)
    have hl : 0 ≤ min x 1 - min x (t n) :=
      sub_nonneg.mpr (min_le_min_left x (ht n).2)
    have hu : min x 1 - min x (t n) ≤ 1 - t n := by
      rcases le_total x (t n) with h | h
      · rw [min_eq_left h, min_eq_left (h.trans (ht n).2), sub_self]
        exact hd.le
      · rw [min_eq_right h]
        exact sub_le_sub_right (min_le_right _ _) _
    have hc : ‖(1 - t n)⁻¹ * (min x 1 - min x (t n))‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hd.le) hl),
        ← div_eq_inv_mul]
      exact div_le_one_of_le₀ hu hd.le
    dsimp only [F]
    rw [← sub_mul, ← mul_assoc, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
    rw [ae_iff]
    simp
  have hconv : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hmem, ae_restrict_of_ae hne] with x hx hxne
    have hxlt : x < 1 := lt_of_le_of_ne hx.2 hxne
    have hev : ∀ᶠ n in atTop, x < t n :=
      (tendsto_const_nhds (x := x)).eventually_lt htlim hxlt
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    simp [F, min_eq_left hx.2, min_eq_left hn.le]
  have hlim : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (0 : ℝ)) := by
    simpa using
      (tendsto_integral_of_dominated_convergence (fun x => ‖g x‖) hF hg₁.norm hbound hconv)
  have hvalue (n : ℕ) : (∫ x, F n x ∂μ) = 1 := by
    have h1 : (1 : ℝ) ∈ Icc 0 1 := by simp
    rw [show (fun x => F n x) =
        fun x => (1 - t n)⁻¹ * (min x 1 * g x - min x (t n) * g x) from rfl,
      integral_const_mul, integral_sub (hm 1 h1) (hm (t n) (ht n)),
      hI 1 h1, hI (t n) (ht n)]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_gt (hlt n)))
  have hone : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hvalue n).symm))
  exact zero_ne_one (tendsto_nhds_unique hlim hone)
