import OMAStatements.S_mo_375062

open Filter MeasureTheory OMA.S_mo_375062
open scoped ENNReal NNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_375062.main := by
  classical
  intro Ω _ μ _ Xn X _ _ hmeas_n hmeas hclose hpaths
  have hmem : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ NeverHits (Xn n) ↔ ω ∈ NeverHits X := by
    filter_upwards [hclose, hpaths] with ω hω hpath
    rcases hpath with ⟨c, hc, hmargin⟩ | ⟨t, ht⟩
    · have hX : ω ∈ NeverHits X := fun t =>
        (mul_pos hc (by positivity)).trans_le (hmargin t)
      filter_upwards [hω (c / 2) (by positivity)] with n hn
      refine iff_of_true ?_ hX
      intro t
      have hgap : c / 2 * (1 + (t : ℝ)) < c * (1 + (t : ℝ)) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      linarith [(abs_le.mp (hn t)).1, hmargin t]
    · have hweight : 0 < 1 + (t : ℝ) := by positivity
      let ε : ℝ := (-X ω t / 2) / (1 + (t : ℝ))
      have hε : 0 < ε := div_pos (by linarith) hweight
      have hscale : ε * (1 + (t : ℝ)) = -X ω t / 2 := div_mul_cancel₀ _ hweight.ne'
      filter_upwards [hω ε hε] with n hn
      refine iff_of_false ?_ (fun h => ht.not_gt (h t))
      intro h
      have hpos : 0 < Xn n ω t := h t
      have hu := (abs_le.mp (hn t)).2
      rw [hscale] at hu
      linarith
  have hlim : ∀ᵐ ω ∂μ,
      Tendsto (fun n => (NeverHits (Xn n)).indicator (1 : Ω → ℝ≥0∞) ω) atTop
        (𝓝 ((NeverHits X).indicator (1 : Ω → ℝ≥0∞) ω)) := by
    filter_upwards [hmem] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    simp only [Set.indicator, hn]
  have hbound (n : ℕ) : (NeverHits (Xn n)).indicator (1 : Ω → ℝ≥0∞) ≤ᵐ[μ] 1 :=
    ae_of_all μ fun ω => Set.indicator_le_self _ _ ω
  have hprob : (fun n => μ (NeverHits (Xn n))) =
      (fun n => ∫⁻ ω, (NeverHits (Xn n)).indicator (1 : Ω → ℝ≥0∞) ω ∂μ) :=
    funext fun n => (lintegral_indicator_one (hmeas_n n)).symm
  rw [hprob, ← lintegral_indicator_one hmeas]
  exact tendsto_lintegral_of_dominated_convergence (1 : Ω → ℝ≥0∞)
    (fun n => measurable_const.indicator (hmeas_n n)) hbound (by simp) hlim
