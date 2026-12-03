import OMAStatements.S_mo_433664

open OMA.S_mo_433664
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  let d : ℝ → ℝ := fun t => Real.pi * Real.sqrt (t * (1 - t))
  have hpoly : Continuous (fun t : ℝ => t * (1 - t)) :=
    continuous_id.mul
      ((continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).sub continuous_id)
  have hcont : Continuous d :=
    (continuous_const : Continuous (fun _ : ℝ => Real.pi)).mul
      (Real.continuous_sqrt.comp hpoly)
  have hzero : d 0 = 0 := by
    simp [d, Real.sqrt_zero]
  have hlim : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (hcont.tendsto' 0 0 hzero).mono_left nhdsWithin_le_nhds
    · have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioi (0 : ℝ) :=
        eventually_mem_nhdsWithin
      have hzero_lt : (0 : ℝ) ∈ Set.Iio 1 := by
        change (0 : ℝ) < 1
        exact zero_lt_one
      have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Iio (1 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds hzero_lt)
      filter_upwards [hpos, hlt] with t ht0 ht1
      change 0 < t at ht0
      change t < 1 at ht1
      change 0 < Real.pi * Real.sqrt (t * (1 - t))
      exact mul_pos Real.pi_pos (Real.sqrt_pos.2 (mul_pos ht0 (sub_pos.mpr ht1)))
  change Tendsto (fun t : ℝ => 1 / d t) (𝓝[>] (0 : ℝ)) atTop
  simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hlim
