import OMAStatements.S_mo_371425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371425.main := by
  intro p r hr
  have hdiam : Metric.diam (Metric.ball p r) = 2 * r := by
    apply le_antisymm
    · apply Metric.diam_le_of_forall_dist_le (by linarith)
      intro x hx y hy
      rw [Metric.mem_ball] at hx hy
      have h1 : dist x y ≤ dist x p + dist p y := dist_triangle x p y
      rw [dist_comm p y] at h1
      linarith
    · apply le_of_forall_pos_le_add
      intro ε hε
      set δ := min (ε / 2) (r / 2)
      have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_le_ε : δ ≤ ε / 2 := min_le_left _ _
      have hδ_le_r : δ ≤ r / 2 := min_le_right _ _
      have hx : p - (r - δ) ∈ Metric.ball p r := by
        rw [Metric.mem_ball, Real.dist_eq]
        rw [abs_of_neg (by linarith)]
        linarith
      have hy : p + (r - δ) ∈ Metric.ball p r := by
        rw [Metric.mem_ball, Real.dist_eq]
        rw [abs_of_pos (by linarith)]
        linarith
      have hdist : dist (p - (r - δ)) (p + (r - δ)) ≤ Metric.diam (Metric.ball p r) :=
        Metric.dist_le_diam_of_mem Metric.isBounded_ball hx hy
      rw [Real.dist_eq, abs_of_neg (by linarith)] at hdist
      linarith
  rw [hdiam]
  field_simp
