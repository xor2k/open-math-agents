import OMAStatements.S_mo_313026

theorem OMA.solution : type_of% @OMA.S_mo_313026.main := by
  intro Ω V G B T _ μ _ _ _ _ _ _ _ _ val grad D N S _ g gh f h u uh
    huD huhS huhD hu huh mesh C K hmesh hC hK hdual w hwS hwD lift hliftD
  let e := u - uh
  have horth (v : V) (hvS : v ∈ S) (hvD : D v = 0) :
      inner ℝ (grad e) (grad v) = 0 := by
    dsimp only [e]
    rw [map_sub, inner_sub_left, hu v hvD, huh v hvS hvD, sub_self]
  have hsplit : grad (u - w) = grad e + grad (uh - w) := by
    dsimp only [e]
    rw [← map_add]
    congr 1
    abel
  have henergy : ‖grad e‖ ≤ ‖grad (u - w)‖ := by
    have hwuhD : D (uh - w) = 0 := by simp [huhD, hwD]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hsplit, norm_add_sq_real, horth (uh - w) (S.sub_mem huhS hwS) hwuhD,
      mul_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨henergy, ?_⟩
  let q := val e
  change ‖q‖ ≤ _
  by_cases hq : ‖q‖ = 0
  · rw [hq]
    positivity
  obtain ⟨z, _, hz, hzBound, zh, hzhS, hzhD, hzhBound⟩ := hdual q
  have heD : D (e - lift) = 0 := by simp [e, huD, huhD, hliftD]
  have hdualEq := hz (e - lift) heD
  simp only [map_sub, inner_sub_left] at hdualEq
  change _ = inner ℝ q q - inner ℝ (val lift) q at hdualEq
  have hzOrth : inner ℝ (grad e) (grad (z - zh)) = inner ℝ (grad e) (grad z) := by
    rw [map_sub grad z zh, inner_sub_right, horth zh hzhS hzhD, sub_zero]
  have hidentity :
      ‖q‖ * ‖q‖ = inner ℝ (grad e) (grad (z - zh)) + inner ℝ (val lift) q +
        (-inner ℝ (grad lift) (grad z)) := by
    rw [← pow_two, ← real_inner_self_eq_norm_sq, hzOrth]
    linarith only [hdualEq]
  have herrBound :
      inner ℝ (grad e) (grad (z - zh)) ≤ ‖grad (u - w)‖ * (C * mesh * ‖q‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul henergy hzhBound (norm_nonneg _) (norm_nonneg _))
  have hliftBound : -inner ℝ (grad lift) (grad z) ≤ ‖grad lift‖ * (K * ‖q‖) := by
    calc
      -inner ℝ (grad lift) (grad z) ≤ |inner ℝ (grad lift) (grad z)| := neg_le_abs _
      _ ≤ ‖grad lift‖ * ‖grad z‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖grad lift‖ * (K * ‖q‖) := mul_le_mul_of_nonneg_left hzBound (norm_nonneg _)
  refine le_of_mul_le_mul_of_pos_right ?_ (lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq))
  calc
    ‖q‖ * ‖q‖ ≤ ‖grad (u - w)‖ * (C * mesh * ‖q‖) + ‖val lift‖ * ‖q‖ +
        ‖grad lift‖ * (K * ‖q‖) := by
      rw [hidentity]
      exact add_le_add (add_le_add herrBound (real_inner_le_norm _ _)) hliftBound
    _ = (C * mesh * ‖grad (u - w)‖ + ‖val lift‖ + K * ‖grad lift‖) * ‖q‖ := by ring
