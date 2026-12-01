import OMAStatements.S_mo_85743

open MeasureTheory
open scoped ContDiff

/-- For the identity action, the first-coordinate seminorm vanishes on the
constant orbit of `(0, 1)`, which has infinite integral of its norm. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85743.main) := by
  intro h
  let π : ℝ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    fun _ ↦ ContinuousLinearMap.id ℂ (ℂ × ℂ)
  let p : Seminorm ℂ (ℂ × ℂ) := (normSeminorm ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ)
  have hp : p ≠ 0 := by
    intro hp0
    have hvalue := congrArg (fun q : Seminorm ℂ (ℂ × ℂ) ↦ q (1, 0)) hp0
    simp [p] at hvalue
  have hp_cont : Continuous p := by
    change Continuous (fun z : ℂ × ℂ ↦ ‖z.1‖)
    exact continuous_fst.norm
  have hp_int : Integrable (fun t ↦ p ((1 : ℂ) • π t (0, 1))) volume := by
    simp [p, π]
  have h_int := h π (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ ↦ contDiff_const)
    (fun _ ↦ 1) contDiff_const (0, 1) p hp hp_cont hp_int
  have hconst : Integrable (fun _ : ℝ ↦ ((0, 1) : ℂ × ℂ)) volume := by
    simpa [π] using h_int
  have hv : ((0, 1) : ℂ × ℂ) ≠ 0 := by simp
  have hfinite := (integrable_const_iff_isFiniteMeasure hv).mp hconst
  exact (ne_of_lt hfinite.measure_univ_lt_top) Real.volume_univ
