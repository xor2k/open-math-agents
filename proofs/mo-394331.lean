import OMAStatements.S_mo_394331

open Set Metric MeasureTheory

/-- A singleton exterior has zero volume, so it contributes zero potential even when
points on the boundary of the inner ball have different distances to it. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394331.main) := by
  intro h
  let E := EuclideanSpace ℝ (Fin 2)
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  have hr : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let center : E := (2 : ℝ) • a
  let Ω : Set E := {0}ᶜ
  let U : Set E := ball center ‖a‖
  have hUΩ : U ⊆ Ω := by
    intro x hx
    change x ∉ ({0} : Set E)
    intro hx0
    have hdist : dist (0 : E) center < ‖a‖ := Set.mem_singleton_iff.mp hx0 ▸ hx
    rw [dist_zero_left, norm_smul_of_nonneg (t := (2 : ℝ)) (by norm_num)] at hdist
    linarith
  have hzero : (volume : Measure E).restrict Ωᶜ = 0 := by
    rw [Measure.restrict_eq_zero]
    simp [Ω]
  obtain ⟨d, hd⟩ :=
    h 2 1 (by norm_num) Ω U 0
      isClosed_singleton.isOpen_compl isOpen_ball ⟨center, mem_ball_self hr⟩ hUΩ
      (fun _ _ => by
        unfold IntegrableOn
        rw [hzero]
        exact integrable_zero_measure)
      (fun _ _ => by rw [hzero, integral_zero_measure])
  have hΩ : frontier Ω = ({0} : Set E) := by
    simp [Ω, frontier, interior_singleton]
  have hU : frontier U = sphere center ‖a‖ := frontier_ball center hr.ne'
  have haU : a ∈ frontier U := by
    rw [hU, mem_sphere, dist_eq_norm]
    have heq : a - center = -a := by
      dsimp [center]
      module
    rw [heq, norm_neg]
  have hbU : (3 : ℝ) • a ∈ frontier U := by
    rw [hU, mem_sphere, dist_eq_norm]
    have heq : (3 : ℝ) • a - center = a := by
      dsimp [center]
      module
    rw [heq]
  have hda := hd a haU
  have hdb := hd ((3 : ℝ) • a) hbU
  rw [hΩ, infDist_singleton, dist_zero_right] at hda hdb
  rw [norm_smul_of_nonneg (by norm_num)] at hdb
  linarith
