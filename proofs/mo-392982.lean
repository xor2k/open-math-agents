import OMAStatements.S_mo_392982

open MeasureTheory
open OMA.S_mo_392982

theorem OMA.solution : type_of% @OMA.S_mo_392982.main := by
  classical
  intro d μ _ S hS ε r p _ hr _ hp hint havg hcap
  have hmin (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      ∃ y ∈ S, dist x y ^ 2 = distortion S hS x :=
    Finset.mem_image.mp (Finset.min'_mem _ _)
  let caps := ⋃ y ∈ S, Metric.closedBall y r
  have hsublevel : {x | distortion S hS x ≤ r ^ 2} = caps := by
    ext x
    simp only [caps, Set.mem_ofPred_eq, Set.mem_iUnion, Metric.mem_closedBall]
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := hmin x
      exact ⟨y, hy, (sq_le_sq₀ dist_nonneg hr.le).mp (hxy.trans_le hx)⟩
    · rintro ⟨y, hy, hxy⟩
      exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy)).trans
        ((sq_le_sq₀ dist_nonneg hr.le).mpr hxy)
  have hc : MeasurableSet caps :=
    MeasurableSet.biUnion (Finset.countable_toSet S) fun _ _ => Metric.isClosed_closedBall.measurableSet
  have hnonneg : 0 ≤ᵐ[μ] distortion S hS := by
    refine ae_of_all μ fun x => ?_
    obtain ⟨y, _, hxy⟩ := hmin x
    rw [← hxy]
    exact sq_nonneg _
  have htail : μ.real capsᶜ ≤ ε / r ^ 2 := by
    have hsubset : capsᶜ ⊆ {x | r ^ 2 ≤ distortion S hS x} := by
      rw [← hsublevel]
      intro x hx
      exact (lt_of_not_ge (show ¬ distortion S hS x ≤ r ^ 2 from hx)).le
    apply (le_div_iff₀ (pow_pos hr 2)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsubset) (sq_nonneg r)).trans
      ((mul_meas_ge_le_integral_of_nonneg hnonneg hint _).trans havg)
  have hlower : 1 - ε / r ^ 2 ≤ μ.real caps := by
    apply sub_le_comm.mp
    simpa only [measureReal_compl hc, probReal_univ] using htail
  apply (div_le_iff₀ hp).mpr
  calc
    1 - ε / r ^ 2 ≤ μ.real caps := hlower
    _ ≤ ∑ y ∈ S, μ.real (Metric.closedBall y r) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ S, p := Finset.sum_le_sum hcap
    _ = (S.card : ℝ) * p := by simp
