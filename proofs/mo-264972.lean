import OMAStatements.S_mo_264972
open OMA.S_mo_264972
open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_264972.main := by
  classical
  intro Ω _ μ _ T hT hd Y hm hc
  let X : ℝ → Ω → ℝ := fun t w => if T w = t then Y t w + 1 else Y t w
  have hXae (t : ℝ) : X t =ᵐ[μ] Y t := by
    filter_upwards [hd t] with w hw
    simp [X, hw]
  refine ⟨X, ?_, hXae, ?_, ?_⟩
  · intro t
    have hs : MeasurableSet {w | T w = t} := hT (measurableSet_singleton t)
    exact Measurable.ite hs ((hm t).add measurable_const) (hm t)
  · intro n s
    apply Measure.map_congr
    have ha : ∀ᵐ w ∂μ, ∀ i : Fin n, X (s i) w = Y (s i) w :=
      ae_all_iff.mpr fun i => hXae (s i)
    filter_upwards [ha] with w hw
    exact funext hw
  · filter_upwards [hc] with w hw
    intro hx
    have hop : IsOpen {t : ℝ | X t w ≠ Y t w} :=
      (isClosed_eq hx hw).isOpen_compl
    have hmem : T w ∈ {t : ℝ | X t w ≠ Y t w} := by
      change X (T w) w ≠ Y (T w) w
      simp only [X, if_pos rfl]
      intro he
      linarith
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hop (T w) hmem
    have ht : T w ≠ T w + ε / 2 := by linarith
    have hb : T w + ε / 2 ∈ Metric.ball (T w) ε := by
      have he : T w + ε / 2 - T w = ε / 2 := by ring
      rw [Metric.mem_ball, Real.dist_eq, he, abs_of_pos (by linarith : 0 < ε / 2)]
      linarith
    have hn : X (T w + ε / 2) w ≠ Y (T w + ε / 2) w := hball hb
    exact hn (by simp [X, ht])
