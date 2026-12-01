import OMAStatements.S_mo_197975

open Polynomial OMA.S_mo_197975

private theorem truncTaylor_eq_eval_add {r : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ r)
    (z t : ℂ) : truncTaylor r p z t = p.eval (z + t) := by
  have hdeg : (taylor z p).natDegree < r + 1 := by
    rw [natDegree_taylor]
    exact Nat.lt_succ_of_le hp
  rw [← add_comm t z, ← taylor_eval, eval_eq_sum_range' hdeg]
  simp only [truncTaylor, taylor_coeff]

private theorem truncTaylor_cubic (z : ℂ) :
    truncTaylor 2 (X ^ 3 : ℂ[X]) z 1 + 1 = (z + 1) ^ 3 := by
  have hdeg : (X ^ 3 : ℂ[X]).natDegree = 3 := natDegree_X_pow 3
  have htop : hasseDeriv 3 (X ^ 3 : ℂ[X]) = 1 := by
    have h := hasseDeriv_natDegree_eq_C (X ^ 3 : ℂ[X])
    simpa only [hdeg, leadingCoeff_X_pow, C_1] using h
  simpa only [truncTaylor, Finset.sum_range_succ (n := 3), htop, eval_one, one_pow, mul_one,
    eval_pow, eval_X] using
    truncTaylor_eq_eval_add (r := 3) hdeg.le z 1

theorem OMA.solution : type_of% @OMA.S_mo_197975.main := by
  constructor
  · intro r p hp
    refine ⟨truncTaylor_eq_eval_add hp, ?_⟩
    intro hstable z t hz ht
    rw [truncTaylor_eq_eval_add hp]
    exact hstable (z + t) (by rw [Complex.add_im]; exact add_pos_of_pos_of_nonneg hz ht)
  · constructor
    · intro z hz
      have hne : z ≠ 0 := by
        intro he
        simp [he] at hz
      simpa only [eval_pow, eval_X] using pow_ne_zero 3 hne
    · -- Subtracting one from the upper-half-plane cube root gives a root of the truncation.
      let ω : ℂ := UpperHalfPlane.ρ
      have hcube : ω ^ 3 = 1 := by
        have hsq : ω ^ 2 = -ω - 1 := UpperHalfPlane.ρ_sq
        linear_combination (ω - 1) * hsq
      refine ⟨ω - 1, ?_, ?_⟩
      · simpa only [Complex.sub_im, Complex.one_im, sub_zero] using UpperHalfPlane.ρ.coe_im_pos
      · have h := truncTaylor_cubic (ω - 1)
        rw [sub_add_cancel, hcube] at h
        exact add_right_cancel (h.trans (zero_add (1 : ℂ)).symm)
