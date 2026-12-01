import OMAStatements.S_mo_482888

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_482888.main := by
  intro a
  let f : ℂ[X] := X ^ 5 + C (5 * a) * X ^ 2 - C a
  let g : ℂ[X] := X ^ 3 + C (2 * a)
  let q : ℂ[X] := X ^ 2 - C (1 / 3)
  change f.discr = _
  have hf : f.natDegree = 5 := by
    dsimp [f]
    compute_degree!
  have hf₅ : f.coeff 5 = 1 := by
    simp only [f, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
    norm_num
  have hg : g.natDegree = 3 := natDegree_X_pow_add_C
  have hg₃ : g.coeff 3 = 1 := by
    norm_num [g, coeff_add, coeff_X_pow, coeff_C]
  have hq : q.natDegree = 2 := natDegree_X_pow_sub_C
  have hq₂ : q.coeff 2 = 1 := by
    norm_num [q, coeff_sub, coeff_X_pow, coeff_C]
  have hderiv : f.derivative = C 5 * (X * g) := by
    simp only [f, g, derivative_sub, derivative_add, derivative_X_pow,
      derivative_C_mul_X_sq, derivative_C, sub_zero, Nat.cast_ofNat, Nat.reduceSub]
    simp only [map_mul, map_ofNat]
    ring
  have hdegree : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hdiscr : f.resultant f.derivative 5 4 = f.discr := by
    have h := resultant_deriv hdegree
    rw [leadingCoeff, hf, hf₅] at h
    norm_num at h
    exact h
  rw [← hdiscr, hderiv, resultant_C_mul_right]
  have hprod := resultant_mul_right f X g 5 hf.le
  rw [natDegree_X, hg] at hprod
  rw [show 1 + 3 = 4 by decide] at hprod
  rw [hprod]
  have hX : f.resultant X 5 1 = a := by
    have h := resultant_X_pow_right f 5 1 hf.le
    rw [pow_one] at h
    norm_num [f, coeff_sub, coeff_add, coeff_C_mul] at h
    exact h
  rw [hX]
  -- The remainder of the quintic modulo the cubic is (3a q).
  have hdiv_f : f = C (3 * a) * q + g * X ^ 2 := by
    have hc : C (3 * a) * C (1 / 3) = C a := by
      rw [← map_mul]
      congr 1
      ring
    dsimp [f, g, q]
    rw [mul_sub, hc]
    simp only [map_mul, map_ofNat]
    ring
  have hres_f : g.resultant f 3 5 = (3 * a) ^ 3 * g.resultant q 3 2 := by
    rw [hdiv_f, resultant_add_mul_right _ _ _ _ _ (by simp) hg.le]
    have hpad := resultant_add_right_deg g (C (3 * a) * q) 3 2 3
      ((natDegree_C_mul_le _ _).trans hq.le)
    rw [hg₃, one_pow, one_mul] at hpad
    change g.resultant (C (3 * a) * q) 3 5 = _
    rw [hpad, resultant_C_mul_right]
  -- The remainder of the cubic modulo the quadratic is ((X + 6a)/3).
  have hdiv_g : g = C (1 / 3) * (X + C (6 * a)) + q * X := by
    have hc : C (1 / 3) * C (6 * a) = C (2 * a) := by
      rw [← map_mul]
      congr 1
      ring
    dsimp [g, q]
    rw [mul_add, hc]
    ring
  have hres_g : q.resultant g 2 3 = (108 * a ^ 2 - 1) / 27 := by
    rw [hdiv_g, resultant_add_mul_right _ _ _ _ _ (by simp) hq.le]
    have hpad := resultant_add_right_deg q (C (1 / 3) * (X + C (6 * a))) 2 1 2
      ((natDegree_C_mul_le _ _).trans (natDegree_X_add_C _).le)
    rw [hq₂, one_pow, one_mul] at hpad
    change q.resultant (C (1 / 3) * (X + C (6 * a))) 2 3 = _
    rw [hpad, resultant_C_mul_right, resultant_X_add_C_right _ _ _ hq.le]
    simp [q]
    ring
  rw [resultant_comm f g, hres_f, resultant_comm g q, hres_g]
  ring
