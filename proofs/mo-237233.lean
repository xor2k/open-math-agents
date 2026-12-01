import OMAStatements.S_mo_237233

open intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_237233.main := by
  intro u v a hu hv hu_periodic hu''_periodic hv_periodic
  have hu' : ContDiff ℝ 2 (deriv u) := hu.deriv'
  have hu'' : ContDiff ℝ 1 (deriv (deriv u)) := hu'.deriv'
  have hv_end : v 1 = v 0 := by
    simpa only [zero_add] using hv_periodic 0
  have parts {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
      (hf' : Continuous f') (hf_end : f 1 = f 0) :
      (∫ x in (0 : ℝ)..1, f x * deriv v x) = -(∫ x in (0 : ℝ)..1, f' x * v x) := by
    simpa only [hf_end, hv_end, sub_self, zero_sub] using
      (integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1) (fun x _ => hf x)
        (fun x _ => (hv.differentiable_one x).hasDerivAt) (hf'.intervalIntegrable 0 1)
        (hv.continuous_deriv_one.intervalIntegrable 0 1))
  have hu_sq_deriv (x : ℝ) :
      HasDerivAt (fun y => u y ^ 2) (2 * (u x * deriv u x)) x := by
    simpa [mul_assoc] using (hu.differentiable (by norm_num) x).hasDerivAt.fun_pow 2
  have hu_sq_end : u 1 ^ 2 = u 0 ^ 2 := by
    rw [show u 1 = u 0 by simpa only [zero_add] using hu_periodic 0]
  have hu_sq_parts :
      (∫ x in (0 : ℝ)..1, u x ^ 2 * deriv v x) =
        -(2 * (∫ x in (0 : ℝ)..1, (u x * deriv u x) * v x)) := by
    simpa only [mul_assoc, integral_const_mul] using
      (parts hu_sq_deriv (continuous_const.mul (hu.continuous.mul hu'.continuous)) hu_sq_end)
  have hu''_end : deriv (deriv u) 1 = deriv (deriv u) 0 := by
    simpa only [zero_add] using hu''_periodic 0
  have hu''_parts :=
    parts (fun x => (hu''.differentiable_one x).hasDerivAt)
      hu''.continuous_deriv_one hu''_end
  have hTransport : Continuous (fun x => (u x * deriv u x) * v x) :=
    (hu.continuous.mul hu'.continuous).mul hv.continuous
  have hDispersion : Continuous (fun x => deriv (deriv (deriv u)) x * v x) :=
    hu''.continuous_deriv_one.mul hv.continuous
  rw [show (∫ x in (0 : ℝ)..1, u x * (u x * deriv v x - v x * deriv u x)) =
      ∫ x in (0 : ℝ)..1, u x ^ 2 * deriv v x - (u x * deriv u x) * v x from
    integral_congr (fun x _ => by ring)]
  rw [show (∫ x in (0 : ℝ)..1, (-3 * u x * deriv u x - a * deriv (deriv (deriv u)) x) * v x) =
      ∫ x in (0 : ℝ)..1, (-3) * ((u x * deriv u x) * v x) -
        a * (deriv (deriv (deriv u)) x * v x) from integral_congr (fun x _ => by ring)]
  rw [integral_sub (f := fun x => u x ^ 2 * deriv v x)
      (((hu.continuous.pow 2).mul hv.continuous_deriv_one).intervalIntegrable 0 1)
      (hTransport.intervalIntegrable 0 1),
    integral_sub (f := fun x => (-3) * ((u x * deriv u x) * v x))
      (g := fun x => a * (deriv (deriv (deriv u)) x * v x))
      ((continuous_const.mul hTransport).intervalIntegrable 0 1)
      ((continuous_const.mul hDispersion).intervalIntegrable 0 1),
    hu_sq_parts, hu''_parts, integral_const_mul, integral_const_mul]
  ring
