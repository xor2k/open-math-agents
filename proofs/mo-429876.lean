import OMAStatements.S_mo_429876

open OMA.S_mo_429876

private theorem rho_sq {d : ℕ} (u v : Tor d) :
    rho u v ^ 2 = ∑ j, dist (u j) (v j) ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem rho_sq_le {d : ℕ} (u v : Tor d) :
    rho u v ^ 2 ≤ (d : ℝ) * (1 / 2) ^ 2 := by
  rw [rho_sq]
  calc
    ∑ j, dist (u j) (v j) ^ 2 ≤ ∑ _j : Fin d, (1 / 2 : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ dist_nonneg ?_ 2
      rw [dist_eq_norm]
      simpa only [abs_one] using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero
    _ = (d : ℝ) * (1 / 2) ^ 2 := by simp

/-- Two points antipodal in every source coordinate force a target dimension proportional
to the source dimension. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429876.main) := by
  rintro ⟨C, -, h⟩
  let B : ℕ := ⌈C * Real.log 2 / (1 / 2 : ℝ) ^ 2⌉₊
  let N := 4 * B + 1
  let x : Fin 2 → Tor N := fun i _ =>
    if i = 0 then ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) else 0
  obtain ⟨n, hn, f, hf⟩ := h 2 N (by decide) (1 / 2) (by norm_num) (by norm_num) x
  change n ≤ B at hn
  have hsource : rho (x 0) (x 1) ^ 2 = (N : ℝ) * (1 / 2) ^ 2 := by
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    rw [rho_sq]
    simp only [x, if_pos rfl, if_neg h01, dist_zero_right, AddCircle.norm_half_period_eq, abs_one]
    simp
  have hscaled : ((1 - (1 / 2 : ℝ)) * rho (x 0) (x 1)) ^ 2 ≤
      rho (f (x 0)) (f (x 1)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (hf 0 1).1 2
  rw [mul_pow, hsource] at hscaled
  have hN : (N : ℝ) = 4 * (B : ℝ) + 1 := by simp [N]
  have hn' : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hn
  linarith only [hscaled, hN, hn', rho_sq_le (f (x 0)) (f (x 1))]
