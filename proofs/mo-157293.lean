import OMAStatements.S_mo_157293
open OMA.S_mo_157293
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_157293.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ _ _ _ μ _ q hq h0 hadd
    have hprod (x : G) : q x * q (-x) = 1 := by
      rw [← hadd, add_neg_cancel, h0]
    have hint (f : G → ℂ) (hf : Continuous f) (hcf : HasCompactSupport f) :
        Integrable (fun x => f x * q (-x)) μ := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact hf.mul (hq.comp continuous_neg)
      · exact hcf.mul_right
    refine ⟨?_, hint, ?_, ?_⟩
    · intro x hx
      simpa [hx] using hprod x
    · intro f g hf hcf hg hcg a b
      unfold laplace
      simp only [add_mul, mul_assoc]
      rw [integral_add ((hint f hf hcf).const_mul a) ((hint g hg hcg).const_mul b),
        integral_const_mul, integral_const_mul]
    · intro hu f
      unfold laplace
      congr 1
      funext x
      have hstar : q x * star (q x) = 1 := by
        change q x * (starRingEnd ℂ) (q x) = 1
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
      have heq : q (-x) = star (q x) :=
        mul_left_cancel₀ (by intro hx; simpa [hx] using hprod x) ((hprod x).trans hstar.symm)
      rw [heq]
  · intro n z
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold weight
      fun_prop
    · simp [weight]
    · intro x y
      simp only [weight, Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib,
        Complex.exp_add]
    · intro f
      simp only [laplace, weight, Pi.neg_apply, Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib]
  · intro s f
    simp only [laplace, Complex.ofReal_neg, mul_neg]
