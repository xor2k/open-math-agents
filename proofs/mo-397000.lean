import OMAStatements.S_mo_397000

open OMA.S_mo_397000 MeasureTheory Metric Filter
open scoped Topology

private theorem one_le_openCoveringNumber (X : Type) [MetricSpace X] (ε : ℝ) :
    1 ≤ openCoveringNumber X ε := by
  unfold openCoveringNumber
  refine le_iInf fun n ↦ le_iInf fun hn ↦ le_iInf fun _ ↦ ?_
  exact_mod_cast hn

theorem OMA.solution : type_of% @OMA.S_mo_397000.main := by
  intro X _ _ _ _ _ r hr
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨C, _, hC⟩ x ε hε
      by_contra hfinite
      let ρ (n : ℕ) : ℝ := ε / ((n : ℝ) + 1)
      have hρpos (n : ℕ) : 0 < ρ n := by
        dsimp [ρ]
        positivity
      have hρ : Tendsto ρ atTop (𝓝 0) := by
        simpa [ρ, div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε
      have hanti : Antitone (fun n ↦ ball x (ρ n)) := by
        intro i j hij
        exact ball_subset_ball (div_le_div_of_nonneg_left hε.le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hij 1))
      have hinter : (⋂ n, ball x (ρ n)) = {x} := by
        ext y
        constructor
        · intro hy
          have hd : dist y x ≤ 0 :=
            ge_of_tendsto' hρ fun n ↦ (mem_ball.mp (Set.mem_iInter.mp hy n)).le
          exact Set.mem_singleton_iff.mpr (dist_le_zero.mp hd)
        · intro hy
          rw [Set.mem_singleton_iff.mp hy]
          exact Set.mem_iInter.mpr fun n ↦ mem_ball_self (hρpos n)
      have hnull : μH[r] ({x} : Set X) = 0 :=
        (Measure.nullSingletonClass_hausdorff X hr).measure_singleton x
      have hlim : Tendsto (fun n ↦ μH[r] (ball x (ρ n))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, hinter, hnull] using
          (tendsto_measure_iInter_atTop (μ := (μH[r] : Measure X))
            (fun _ ↦ measurableSet_ball.nullMeasurableSet) hanti
            ⟨0, by simpa [ρ] using hfinite⟩)
      have hmul : Tendsto (fun n ↦ (C : ENNReal) * μH[r] (ball x (ρ n))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul (a := (C : ENNReal)) hlim (Or.inr ENNReal.coe_ne_top)
      have hone : (1 : ENNReal) ≤ 0 := ge_of_tendsto' hmul fun n ↦
        (one_le_openCoveringNumber X (ρ n)).trans <|
          (hC (ρ n) (hρpos n)).trans <|
            mul_le_mul_right (iInf_le (fun y : X ↦ μH[r] (ball y (ρ n))) x) _
      exact (not_le_of_gt zero_lt_one) hone
    · intro h
      refine ⟨1, zero_lt_one, fun ε hε ↦ ?_⟩
      simp [h _ ε hε]
  · rintro ⟨κ, ε₀, _, hε₀, h⟩
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (κ * ε ^ r))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal ((hid.rpow_const_nhds_zero hr).const_mul κ)
    have hone : (1 : ENNReal) ≤ 0 := ge_of_tendsto hlim <| by
      filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
      exact (one_le_openCoveringNumber X ε).trans (h ε hε)
    exact (not_le_of_gt zero_lt_one) hone
