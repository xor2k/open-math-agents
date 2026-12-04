import OMAStatements.S_mo_277841

open OMA.S_mo_277841
open MeasureTheory Filter Asymptotics
open scoped Topology

lemma OMA.mo277841_interval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 3)
    (hlen : b - a = 1) :
    IsProbabilityMeasure (volume.restrict (Set.Ico a b)) ∧
      (volume.restrict (Set.Ico a b)).AbsolutelyContinuous volume ∧
      (volume.restrict (Set.Ico a b)) (Set.Icc (0 : ℝ) 3)ᶜ = 0 := by
  refine ⟨isProbabilityMeasure_iff.mpr ?_, Measure.absolutelyContinuous_restrict, ?_⟩
  · rw [Measure.restrict_apply_univ, Real.volume_Ico, hlen, ENNReal.ofReal_one]
  · have hinter : (Set.Icc (0 : ℝ) 3)ᶜ ∩ Set.Ico a b = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro x hx
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 3 :=
        ⟨ha.trans hx.2.1, hx.2.2.le.trans hb⟩
      have hxnot : x ∉ Set.Icc (0 : ℝ) 3 := hx.1
      exact (hxnot hxIcc).elim
    rw [Measure.restrict_apply measurableSet_Icc.compl, hinter, measure_empty]

theorem OMA.solution : type_of% @OMA.S_mo_277841.main := by
  classical
  let μ₀ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  let μ₁ : Measure ℝ := volume.restrict (Set.Ico (1 : ℝ) 2)
  let P : ℝ → Measure ℝ := fun t => if t = 0 then μ₀ else μ₁
  have hP₀ : P 0 = μ₀ := if_pos rfl
  have haway (t : ℝ) (ht : t ≠ 0) : P t = μ₁ := if_neg ht
  have hP₁ : P 1 = μ₁ := haway 1 one_ne_zero
  refine ⟨P, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = 0
    · rw [ht, hP₀]
      exact OMA.mo277841_interval (a := 0) (b := 1) (by norm_num) (by norm_num)
        (by norm_num)
    · rw [haway t ht]
      exact OMA.mo277841_interval (a := 1) (b := 2) (by norm_num) (by norm_num)
        (by norm_num)
  · rw [hP₁, hP₀]
    intro heq
    have hinter : Set.Ico (0 : ℝ) 1 ∩ Set.Ico 1 2 = ∅ := by
      apply Set.eq_empty_of_subset_empty
      intro x hx
      exact ((not_lt_of_ge hx.2.1) hx.1.2).elim
    have hmass₀ : μ₀ (Set.Ico (0 : ℝ) 1) = 1 := by
      dsimp only [μ₀]
      rw [Measure.restrict_apply_self, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
    have hmass₁ : μ₁ (Set.Ico (0 : ℝ) 1) = 0 := by
      dsimp only [μ₁]
      rw [Measure.restrict_apply measurableSet_Ico, hinter, measure_empty]
    have hmass := congrArg (fun μ : Measure ℝ => μ (Set.Ico (0 : ℝ) 1)) heq
    change μ₁ (Set.Ico (0 : ℝ) 1) = μ₀ (Set.Ico (0 : ℝ) 1) at hmass
    rw [hmass₁, hmass₀] at hmass
    exact zero_ne_one hmass
  · intro D hzero hne
    have hnot : ¬ ContinuousAt (fun t : ℝ => D (P t) (P 0)) 0 := by
      intro hc
      have hlim₀ : Tendsto (fun t : ℝ => D (P t) (P 0))
          (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa only [hzero] using hc.tendsto
      have hmem : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ ({0} : Set ℝ)ᶜ :=
        eventually_mem_nhdsWithin
      have hevent : (fun _ : ℝ => D (P 1) (P 0)) =ᶠ[𝓝[≠] (0 : ℝ)]
          (fun t : ℝ => D (P t) (P 0)) := by
        filter_upwards [hmem] with t ht
        have ht' : t ≠ 0 := by
          simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using ht
        change D (P 1) (P 0) = D (P t) (P 0)
        rw [hP₁, haway t ht']
      have hlim₁ : Tendsto (fun t : ℝ => D (P t) (P 0))
          (𝓝[≠] (0 : ℝ)) (𝓝 (D (P 1) (P 0))) :=
        Filter.Tendsto.congr' hevent tendsto_const_nhds
      exact hne (tendsto_nhds_unique hlim₁ (hlim₀.mono_left nhdsWithin_le_nhds))
    refine ⟨hnot, ?_⟩
    rintro ⟨a, b, hremainder⟩
    apply hnot
    have hsq_cont : ContinuousAt (fun t : ℝ => t ^ 2) 0 := by fun_prop
    have hsq : Tendsto (fun t : ℝ => t ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hsq_cont.tendsto
    have hpoly_cont : ContinuousAt (fun t : ℝ => a * t + b * t ^ 2) 0 := by
      fun_prop
    have hpoly : Tendsto (fun t : ℝ => a * t + b * t ^ 2)
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hpoly_cont.tendsto
    change Tendsto (fun t : ℝ => D (P t) (P 0)) (𝓝 (0 : ℝ)) (𝓝 (D (P 0) (P 0)))
    rw [hzero]
    simpa only [hzero, sub_zero, sub_add_cancel, add_zero] using
      (hremainder.trans_tendsto hsq).add hpoly
