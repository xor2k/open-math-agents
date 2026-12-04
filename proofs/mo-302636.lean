import OMAStatements.S_mo_302636

open OMA.S_mo_302636

private noncomputable def omaWave (a : ℂ) (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((x : ℂ) - a * (t : ℂ)))

private lemma oma_wave_eq (a b : ℂ) (ha : a = 1 + b) (x t : ℝ) :
    - deriv (fun y : ℝ => deriv (fun z : ℝ => omaWave a z t) y) x
      + b * omaWave a x t = Complex.I * deriv (fun s : ℝ => omaWave a x s) t := by
  have hc (y : ℝ) : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y :=
    Complex.ofRealCLM.hasDerivAt
  have hx (y : ℝ) :
      HasDerivAt (fun z : ℝ => omaWave a z t) (Complex.I * omaWave a y t) y := by
    simpa only [omaWave, mul_one, mul_comm] using
      (((hc y).sub_const (a * (t : ℂ))).const_mul Complex.I).cexp
  have ht (s : ℝ) :
      HasDerivAt (fun r : ℝ => omaWave a x r)
        ((Complex.I * -a) * omaWave a x s) s := by
    simpa only [omaWave, mul_one, mul_comm] using
      ((((hc s).const_mul a).const_sub (x : ℂ)).const_mul Complex.I).cexp
  have hx' (y : ℝ) :
      deriv (fun z : ℝ => omaWave a z t) y = Complex.I * omaWave a y t := (hx y).deriv
  simp_rw [hx']
  rw [((hx x).const_mul Complex.I).deriv, (ht t).deriv, ha]
  linear_combination (b * omaWave (1 + b) x t) * Complex.I_mul_I

theorem OMA.solution : type_of% @OMA.S_mo_302636.main := by
  intro T hT
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x t
    simpa [omaWave, f0, g0] using (oma_wave_eq 1 0 (by norm_num) x t)
  · intro x t
    simpa [omaWave, f1, g1] using
      (oma_wave_eq (↑(1 + 2 * Real.pi / T : ℝ)) (↑(2 * Real.pi / T : ℝ))
        (by
          push_cast
          rfl) x t)
  · intro x
    simp [f0, f1]
  · intro x
    have hprod : (1 + 2 * Real.pi / T) * T = T + 2 * Real.pi := by
      field_simp [ne_of_gt hT]
    have hprod' :
        (↑(1 + 2 * Real.pi / T : ℝ) : ℂ) * (T : ℂ) = (T : ℂ) + 2 * (Real.pi : ℂ) := by
      exact_mod_cast hprod
    have hphase :
        Complex.I * ((x : ℂ) - (↑(1 + 2 * Real.pi / T : ℝ) : ℂ) * (T : ℂ)) =
          Complex.I * ((x : ℂ) - (T : ℂ)) + -(2 * (Real.pi : ℂ) * Complex.I) := by
      rw [hprod']
      ring
    rw [f1, f0, hphase, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I,
      inv_one, mul_one]
  · intro h
    have hzero : (0 : ℝ) = 2 * Real.pi / T := congrFun h 0
    exact (ne_of_gt (div_pos (mul_pos (by norm_num) Real.pi_pos) hT)) hzero.symm
