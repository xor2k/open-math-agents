import OMAStatements.S_mo_278530

open MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_278530.main := by
  intro α E _ _ _ _ μ _ f s h
  have hs (n : ℕ) : Integrable (s n) μ := (s n).integrable_of_isFiniteMeasure
  have hm : StronglyMeasurable f := ⟨s, h.tendsto_at⟩
  have hu := Metric.tendstoUniformly_iff.mp h
  obtain ⟨N, hN⟩ := (hu 1 zero_lt_one).exists
  have hf : Integrable f μ := by
    refine ((integrable_const (1 : ℝ)).add (hs N).norm).mono' hm.aestronglyMeasurable ?_
    refine ae_of_all μ fun x ↦ ?_
    calc
      ‖f x‖ ≤ dist (f x) (s N x) + ‖s N x‖ := by
        simpa only [dist_zero_right] using dist_triangle (f x) (s N x) 0
      _ ≤ 1 + ‖s N x‖ := add_le_add_left (hN x).le _
  refine ⟨hf, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  let m := μ.real Set.univ
  have hm₁ : 0 < m + 1 := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  have hδ : 0 < ε / (m + 1) := div_pos hε hm₁
  filter_upwards [hu _ hδ] with n hn
  rw [(s n).integral_eq_integral (hs n), dist_comm, dist_eq_norm, ← integral_sub hf (hs n)]
  calc
    ‖∫ x, f x - s n x ∂μ‖ ≤ (ε / (m + 1)) * m :=
      norm_integral_le_of_norm_le_const (ae_of_all μ fun x ↦ by
        simpa only [dist_eq_norm] using (hn x).le)
    _ < (ε / (m + 1)) * (m + 1) := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) hδ
    _ = ε := div_mul_cancel₀ _ hm₁.ne'
