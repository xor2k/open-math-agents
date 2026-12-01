import OMAStatements.S_mo_461660

open Real Filter OMA.S_mo_461660
open scoped Topology

private theorem ynorm_first_atom (t : ℝ) {z : ℝ} (hz : z ≠ 0) :
    ynorm (exp (-t)) 0 z = exp (z - t) := by
  rw [ynorm, mass, zero_rpow (one_div_ne_zero hz), add_zero,
    ← exp_mul, ← exp_add, ← exp_mul]
  congr 1
  field_simp
  ring

private theorem prescribed_first_atom (t v : ℝ) {z : ℝ} (hz : z ≠ 0) :
    prescribed (exp (-t)) 0 z v = exp (z - t) * (-1 - v * z) := by
  have hweight : exp 1 * exp (-t) ^ (1 / z) / mass (exp (-t)) 0 z = 1 := by
    rw [mass, zero_rpow (one_div_ne_zero hz), add_zero, div_self (by positivity)]
  have hlog : log (exp (-t) / exp (z - t)) = -z := by
    rw [log_div (exp_ne_zero _) (exp_ne_zero _), log_exp, log_exp]
    ring
  simp only [prescribed, ynorm_first_atom t hz, hweight, hlog, one_mul, sub_self, zero_mul,
    add_zero]
  congr 1
  field_simp
  ring

private theorem ynorm_second_atom {b z : ℝ} (hb : 0 ≤ b) (hz : z ≠ 0) :
    ynorm 0 b z = b := by
  rw [ynorm, mass, zero_rpow (one_div_ne_zero hz), mul_zero, zero_add,
    ← rpow_mul hb, div_mul_cancel₀ _ hz, rpow_one]

theorem OMA.solution : type_of% @OMA.S_mo_461660.main := by
  constructor
  · rintro ⟨X, hX⟩
    -- At fixed exponent the derivative of the difference vanishes.
    have htime (z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
        HasDerivAt (fun τ => X τ z - exp (z - τ)) 0 t := by
      have hx : HasDerivAt (fun τ => X τ z) (-exp (z - t)) t := by
        simpa [prescribed_first_atom t 0 hz.1.ne'] using hX t z 0 hz
      have he : HasDerivAt (fun τ : ℝ => exp (z - τ)) (-exp (z - t)) t := by
        simpa using ((hasDerivAt_id' t).const_sub z).exp
      simpa only [sub_self] using hx.fun_sub he
    have hconst (t z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
        X t z - exp (z - t) = X 0 z - exp z := by
      simpa using is_const_of_deriv_eq_zero
        (fun s => (htime z hz s).differentiableAt) (fun s => (htime z hz s).deriv) t 0
    let q : ℝ := 1 / 2
    have hq : q ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [q, Set.mem_Ioo]
    have hnear : ∀ᶠ u : ℝ in 𝓝 0, q + u ∈ Set.Ioo (0 : ℝ) 1 := by
      have hc : ContinuousAt (fun u : ℝ => q + u) 0 :=
        (continuous_const.add continuous_id).continuousAt
      apply hc.preimage_mem_nhds
      simpa only [add_zero] using Ioo_mem_nhds hq.1 hq.2
    -- On a trajectory of slope one, the exponential term is constant.
    have hshift (t : ℝ) :
        HasDerivAt (fun u : ℝ => X 0 (q + u) - exp (q + u))
          (exp (q - t) * (-1 - q)) 0 := by
      have h := hX t q 1 hq
      simp only [prescribed_first_atom t 1 hq.1.ne', one_mul] at h
      have h' := (h.comp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_add t) (by simp)).sub_const
        (exp (q - t))
      simp only [Function.comp_apply, add_sub_cancel_left, mul_one] at h'
      apply h'.congr_of_eventuallyEq
      filter_upwards [hnear] with u hu
      simpa only [show q + u - (t + u) = q - t by ring] using (hconst (t + u) (q + u) hu).symm
    have heq := (hshift 0).unique (hshift 1)
    have hexp : exp (q - 1) < exp (q - 0) := exp_lt_exp.mpr (by linarith)
    have hneg : -1 - q < 0 := by linarith [hq.1]
    exact (ne_of_lt (mul_lt_mul_of_neg_right hexp hneg)) heq
  · rintro ⟨L, hL⟩
    let b : ℝ := exp (1 / 2)
    have hb : 0 < b := exp_pos _
    have hcurve :
        (fun τ : Times => ynorm (exp (-(τ : ℝ)) * 1) 0 (1 / 2 + (τ : ℝ))) =
        (fun τ : Times => ynorm (exp (-(τ : ℝ)) * 0) b (1 / 2 + (τ : ℝ))) := by
      funext τ
      have hz : (1 / 2 + (τ : ℝ) : ℝ) ≠ 0 := by linarith [τ.property.1]
      simp only [mul_one, mul_zero, ynorm_first_atom _ hz, ynorm_second_atom hb.le hz,
        add_sub_cancel_right, b]
    have hleft := hL 1 0 zero_le_one le_rfl (by norm_num)
    have hright := hL 0 b le_rfl hb.le (by simpa using hb)
    rw [hcurve, hright] at hleft
    have hz : (1 / 2 : ℝ) ≠ 0 := by norm_num
    have hzero : prescribed 0 b (1 / 2) 1 = 0 := by
      simp only [prescribed, ynorm_second_atom hb.le hz]
      simp [hb.ne']
    have hone : prescribed 1 0 (1 / 2) 1 = b * (-1 - 1 / 2) := by
      simpa [b] using prescribed_first_atom 0 1 hz
    rw [hzero, hone] at hleft
    exact (ne_of_lt (mul_neg_of_pos_of_neg hb (by norm_num))) hleft.symm
