import OMAStatements.S_mo_503425

open OMA.S_mo_503425

private theorem centers_in_ball {c : ℝ} (hc : c ∈ centers) :
    centers ⊆ Metric.ball c 1 := by
  intro x hx
  simp only [centers, Set.mem_insert_iff, Set.mem_singleton_iff] at hc hx
  rcases hc with rfl | rfl <;> rcases hx with rfl | rfl <;>
    norm_num [Metric.mem_ball, Real.dist_eq]

theorem OMA.solution : type_of% @OMA.S_mo_503425.main := by
  let small : SmallCover :=
    ⟨centers, ⟨1 / 4, by simp [centers],
      (Set.inter_eq_left.mpr (centers_in_ball (by simp [centers]))).symm⟩⟩
  have small_eq (U : SmallCover) : U = small := by
    rcases U.property with ⟨c, hc, hU⟩
    apply Subtype.ext
    change (U : Set ℝ) = centers
    exact hU.trans (Set.inter_eq_left.mpr (centers_in_ball hc))
  rintro ⟨inc, reflectSmall, reflectLarge, _, _, hReflectLarge, hComm⟩
  have hFixed : reflectLarge (inc small) = inc small :=
    (hComm small).symm.trans (congrArg inc (small_eq (reflectSmall small)))
  have hNeg {x : ℝ} (hx : x ∈ (inc small : Set ℝ)) :
      -x ∈ (inc small : Set ℝ) := by
    rw [← hFixed]
    exact hReflectLarge (inc small) ⟨x, hx, rfl⟩
  rcases (inc small).property with ⟨c, hc, hBall⟩
  simp only [centers, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl
  · have hLeft : (-1 : ℝ) ∈ (inc small : Set ℝ) := by
      rw [hBall]
      constructor
      · simp [augmented]
      · norm_num [Metric.mem_ball, Real.dist_eq]
    have hRight := hNeg hLeft
    rw [hBall] at hRight
    have hDist := hRight.2
    norm_num [Metric.mem_ball, Real.dist_eq] at hDist
  · have hRight : (1 : ℝ) ∈ (inc small : Set ℝ) := by
      rw [hBall]
      constructor
      · simp [augmented]
      · norm_num [Metric.mem_ball, Real.dist_eq]
    have hLeft := hNeg hRight
    rw [hBall] at hLeft
    have hDist := hLeft.2
    norm_num [Metric.mem_ball, Real.dist_eq] at hDist
