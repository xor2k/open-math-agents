import OMAStatements.S_mo_222829

open OMA.S_mo_222829
open Filter MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_222829.main := by
  intro h
  let X : Set (Fin 1 → ℝ) := {0}
  have hX : IsCompact X := isCompact_singleton
  have hzero : (volume : Measure (Fin 1 → ℝ)).restrict X = 0 :=
    Measure.restrict_eq_zero.mpr (measure_singleton (0 : Fin 1 → ℝ))
  have hu := h 1 X hX (fun _ => 1) continuousOn_const (fun _ => 0) (by
    intro n hn
    simp [hzero])
  rw [Metric.tendstoUniformlyOn_iff] at hu
  obtain ⟨n, hn⟩ := hu 1 zero_lt_one |>.exists
  have hlt : dist (1 : ℝ) 0 < 1 := by
    simpa [dist_comm] using hn (0 : Fin 1 → ℝ) (by simp [X])
  norm_num [Real.dist_eq] at hlt
