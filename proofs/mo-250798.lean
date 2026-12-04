import OMAStatements.S_mo_250798

open OMA.S_mo_250798

lemma mo250798_midpoint_norm {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (u v : V) :
    ‖(1 / 2 : ℝ) • (u + v)‖ ^ 2 =
      (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 - ‖u - v‖ ^ 2 / 4 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    mul_pow, norm_add_sq_real, norm_sub_sq_real]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_250798.main := by
  intro E F G H _ _ _ _ _ _ _ _ A J D b α x y hα hx hy
  have hx_y := hx y
  have hy_x := hy x
  have hDsq : ‖D y‖ ^ 2 ≤ ‖D x‖ ^ 2 := by
    have hweighted : α * ‖D y‖ ^ 2 ≤ α * ‖D x‖ ^ 2 := by linarith
    exact (mul_le_mul_iff_right₀ hα).mp hweighted
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hDsq, ?_⟩
  let m : E := (1 / 2 : ℝ) • (x + y)
  have hA : A m - b = (1 / 2 : ℝ) • ((A x - b) + (A y - b)) := by
    dsimp [m]
    rw [map_smul, map_add]
    module
  have hJ : J m = (1 / 2 : ℝ) • (J x + J y) := by
    dsimp [m]
    rw [map_smul, map_add]
  have hAdiff : (A x - b) - (A y - b) = A (x - y) := by
    rw [map_sub]
    abel
  have hmid := hx m
  unfold l2Loss at hmid hy_x
  rw [hA, hJ, mo250798_midpoint_norm, mo250798_midpoint_norm, hAdiff,
    ← map_sub J] at hmid
  linarith
