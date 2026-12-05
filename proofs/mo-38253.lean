import OMAStatements.S_mo_38253
open OMA.S_mo_38253
open scoped BigOperators Interval

namespace OMA.S_mo_38253

lemma expandSigns {n : ℕ} (a : Fin n → ℤ) (x : ℝ) :
    (∏ k, (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (x : ℂ)) +
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (x : ℂ)))) =
    ∑ σ : Fin n → Bool, Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((∑ k, if σ k then a k else -(a k) : ℤ) : ℂ) * (x : ℂ)) := by
  classical
  let f (k : Fin n) (b : Bool) : ℂ :=
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((if b then a k else -(a k) : ℤ) : ℂ) * (x : ℂ))
  have h (k : Fin n) : (∑ b : Bool, f k b) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (x : ℂ)) +
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (a k : ℂ) * (x : ℂ)) := by
    rw [Fintype.sum_bool]
    simp only [f, Bool.false_eq_true, if_false, if_true, Int.cast_neg]
    ring_nf
  simp_rw [← h]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro σ _
  unfold f
  rw [← Complex.exp_sum]
  push_cast
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]

lemma integrateMode (s : ℤ) :
    (1 / (2 * (Real.pi : ℂ))) *
      (∫ x in (-Real.pi)..Real.pi, Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (x : ℂ))) =
    if s = 0 then 1 else
      Complex.sin (2 * (Real.pi : ℂ)^2 * (s : ℂ)) /
        (2 * (Real.pi : ℂ)^2 * (s : ℂ)) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases hs : s = 0
  · subst s
    simp [intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    field_simp
    <;> ring
  · rw [if_neg hs]
    let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    have hc : c ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero) hsc
    change (1 / (2 * (Real.pi : ℂ))) *
      (∫ x in (-Real.pi)..Real.pi, Complex.exp (c * (x : ℂ))) = _
    have hd (x : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
        (Complex.exp (c * (x : ℂ))) x := by
      have hh : HasDerivAt (fun z : ℂ => Complex.exp (c * z) / c)
          (Complex.exp (c * (x : ℂ))) (x : ℂ) := by
        simpa [Function.comp_def, hc] using
          (((Complex.hasDerivAt_exp (c * (x : ℂ))).comp (x : ℂ)
            ((hasDerivAt_id (x : ℂ)).const_mul c)).div_const c)
      exact hh.comp_ofReal
    have hi : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        MeasureTheory.volume (-Real.pi) Real.pi :=
      (by fun_prop : Continuous (fun x : ℝ => Complex.exp (c * (x : ℂ)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
    have hpos : c * (Real.pi : ℂ) = (2 * (Real.pi : ℂ)^2 * (s : ℂ)) * Complex.I := by
      dsimp [c]
      ring
    have hneg : c * ((-Real.pi : ℝ) : ℂ) =
        -(2 * (Real.pi : ℂ)^2 * (s : ℂ)) * Complex.I := by
      push_cast
      rw [mul_neg, hpos, neg_mul]
    rw [hpos, hneg, Complex.sin]
    simp only [neg_mul]
    have hI : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
    dsimp [c]
    field_simp [hp, hsc, Complex.I_ne_zero]
    ring_nf
    rw [hI]
    ring

end OMA.S_mo_38253

theorem OMA.solution : type_of% @OMA.S_mo_38253.main := by
  intro n a
  classical
  rw [intervalIntegral.integral_congr (fun x _ => expandSigns a x)]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun σ _ => integrateMode (∑ k, if σ k then a k else -(a k)))
  · intro σ _
    apply Continuous.intervalIntegrable
    fun_prop
