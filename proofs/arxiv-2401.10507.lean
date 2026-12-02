import OMAStatements.S_arxiv_2401_10507

open OMA.S_arxiv_2401_10507

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_10507.main := by
  intro n
  have denom_pos (x : EuclideanSpace ℝ (Fin n)) : 0 < 4 + ‖x‖ ^ 2 := by
    positivity
  have first_coord (s : ℝ) : s * 1 + (1 - s) * (-1) = 2 * s - 1 := by
    ring
  have projection_line (x : EuclideanSpace ℝ (Fin n)) :
      P n x = (2 * (4 / (4 + ‖x‖ ^ 2)) - 1, (4 / (4 + ‖x‖ ^ 2)) • x) := by
    apply Prod.ext
    · change (4 - ‖x‖ ^ 2) / (4 + ‖x‖ ^ 2) = 2 * (4 / (4 + ‖x‖ ^ 2)) - 1
      field_simp [ne_of_gt (denom_pos x)]
      ring
    · rfl
  -- Substituting the line into the sphere equation gives a quadratic with the pole as one root.
  have line_mem_sphere (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
      (2 * s - 1) ^ 2 + ‖s • x‖ ^ 2 = 1 ↔ s = 0 ∨ s = 4 / (4 + ‖x‖ ^ 2) := by
    have factor :
        (2 * s - 1) ^ 2 + s ^ 2 * ‖x‖ ^ 2 - 1 = s * (s * (4 + ‖x‖ ^ 2) - 4) := by
      ring
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← sub_eq_zero, factor,
      mul_eq_zero, sub_eq_zero, eq_div_iff (ne_of_gt (denom_pos x))]
  have line_unique (x : EuclideanSpace ℝ (Fin n)) (s : ℝ)
      (hsphere : (2 * s - 1) ^ 2 + ‖s • x‖ ^ 2 = 1)
      (hpole : ((2 * s - 1, s • x) : ℝ × EuclideanSpace ℝ (Fin n)) ≠ (-1, 0)) :
      (2 * s - 1, s • x) = P n x := by
    rcases (line_mem_sphere x s).mp hsphere with hs | hs
    · subst s
      exact (hpole (by simp)).elim
    · rw [hs, projection_line]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hs : 0 < 4 / (4 + ‖x‖ ^ 2) := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [projection_line]
      exact (line_mem_sphere x _).mpr (Or.inr rfl)
    · refine ⟨4 / (4 + ‖x‖ ^ 2), hs.le, ?_, ?_⟩
      · apply (div_le_iff₀ (denom_pos x)).mpr
        linarith only [sq_nonneg ‖x‖]
      · rw [projection_line]
        simp only [first_coord, smul_zero, add_zero]
    · rw [projection_line]
      intro hp
      have hf := congrArg Prod.fst hp
      change 2 * (4 / (4 + ‖x‖ ^ 2)) - 1 = -1 at hf
      linarith
    · simpa only [first_coord, smul_zero, add_zero] using line_unique x
    · -- adapted from `stereographic_recover` in proofs/EuclideanRamseyCircle.at_most_five_circle_points_ramsey.lean
      change (2 / (1 + (4 - ‖x‖ ^ 2) / (4 + ‖x‖ ^ 2))) • ((4 / (4 + ‖x‖ ^ 2)) • x) = x
      have hsum : 1 + (4 - ‖x‖ ^ 2) / (4 + ‖x‖ ^ 2) = 8 / (4 + ‖x‖ ^ 2) := by
        field_simp [ne_of_gt (denom_pos x)]
        ring
      have hscale : 2 / (8 / (4 + ‖x‖ ^ 2)) * (4 / (4 + ‖x‖ ^ 2)) = 1 := by
        field_simp [ne_of_gt (denom_pos x)]
        norm_num
      rw [smul_smul, hsum, hscale, one_smul]
  · rintro ⟨a, v⟩ hy hpole
    have ha : 1 + a ≠ 0 := by
      intro h
      have ha : a = -1 := by linarith
      subst a
      change (-1 : ℝ) ^ 2 + ‖v‖ ^ 2 = 1 at hy
      have hv : ‖v‖ ^ 2 = 0 := by linarith
      exact hpole (congrArg (fun w => ((-1 : ℝ), w)) (norm_eq_zero.mp (sq_eq_zero_iff.mp hv)))
    constructor
    · refine ⟨2 / (1 + a), Prod.ext ?_ ?_⟩
      · change 1 = (2 / (1 + a)) * a + (1 - 2 / (1 + a)) * (-1)
        field_simp [ha]
        ring
      · simp [sigma]
    · have hscale : ((1 + a) / 2) * (2 / (1 + a)) = 1 := by
        field_simp [ha]
      have hline :
          (2 * ((1 + a) / 2) - 1, ((1 + a) / 2) • sigma n (a, v)) = (a, v) := by
        apply Prod.ext
        · change 2 * ((1 + a) / 2) - 1 = a
          ring
        · change ((1 + a) / 2) • ((2 / (1 + a)) • v) = v
          rw [smul_smul, hscale, one_smul]
      rw [← hline] at hy hpole
      exact (line_unique (sigma n (a, v)) ((1 + a) / 2) hy hpole).symm.trans hline
  · intro x t ht _
    change (4 - ‖x‖ ^ 2) / (4 + ‖x‖ ^ 2) ≤ t ↔ 4 * (1 - t) / (1 + t) ≤ ‖x‖ ^ 2
    have ht' : 0 < 1 + t := by linarith
    rw [div_le_iff₀ (denom_pos x), div_le_iff₀ ht']
    constructor <;> intro h <;> nlinarith only [h]
