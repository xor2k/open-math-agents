import OMAStatements.S_mo_461305

open MeasureTheory ProbabilityTheory Filter Set OMA.S_mo_461305
open scoped ENNReal NNReal Topology

private theorem charFun_mixture {n : ℕ} (w : Fin n → ℝ) (v : Fin n → ℝ≥0)
    (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    charFun (mixture w v) t =
      (↑(∑ i, w i * Real.exp (-(v i : ℝ) / 2 * t ^ 2)) : ℂ) := by
  have hGaussian (i : Fin n) :
      charFun (gaussianReal 0 (v i)) t =
        ↑(Real.exp (-(v i : ℝ) / 2 * t ^ 2)) := by
    rw [charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hIntegrable (i : Fin n) :
      Integrable (fun x : ℝ => Complex.exp ((↑(t * x) : ℂ) * Complex.I))
        (gaussianReal 0 (v i)) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ ?_)
    intro x
    rw [Complex.norm_exp_ofReal_mul_I]
  calc
    charFun (mixture w v) t =
        ∑ i, w i • charFun (gaussianReal 0 (v i)) t := by
      simp only [mixture, charFun_apply_real, ← Complex.ofReal_mul]
      rw [integral_finsetSum_measure]
      · simp only [integral_smul_measure, ENNReal.toReal_ofReal (hw _)]
      · intro i _
        exact (hIntegrable i).smul_measure ENNReal.ofReal_ne_top
    _ = _ := by
      simp only [hGaussian, Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul]

theorem OMA.solution : type_of% @OMA.S_mo_461305.main := by
  intro n w v hw hsum hv
  let f (t : ℝ) := ∑ i, w i * Real.exp (-(v i : ℝ) / 2 * t ^ 2)
  have hchar : charFun (mixture w v) = fun t => (f t : ℂ) :=
    funext (charFun_mixture w v hw)
  have hneg (i : Fin n) : -(v i : ℝ) / 2 < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (NNReal.coe_pos.mpr (hv i))) (by norm_num)
  rw [hchar]
  refine ⟨fun t => Complex.ofReal_im (f t), ?_, ?_⟩
  · intro a ha b _ hab
    change f b < f a
    have hexp (i : Fin n) :
        Real.exp (-(v i : ℝ) / 2 * b ^ 2) < Real.exp (-(v i : ℝ) / 2 * a ^ 2) :=
      Real.exp_lt_exp.mpr
        (mul_lt_mul_of_neg_left (pow_lt_pow_left₀ hab (le_of_lt ha) (by decide)) (hneg i))
    have hpos : 0 < ∑ i, w i := hsum.symm ▸ zero_lt_one
    obtain ⟨i, hi, hwi⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun i _ => hw i)).mp hpos
    exact Finset.sum_lt_sum
      (fun j _ => mul_le_mul_of_nonneg_left (hexp j).le (hw j))
      ⟨i, hi, mul_lt_mul_of_pos_left (hexp i) hwi⟩
  · have hf : Tendsto f atTop (𝓝 0) := by
      have hterm (i : Fin n) :
          Tendsto (fun t : ℝ => w i * Real.exp (-(v i : ℝ) / 2 * t ^ 2)) atTop (𝓝 0) := by
        have hquad : Tendsto (fun t : ℝ => -(v i : ℝ) / 2 * t ^ 2) atTop atBot :=
          (tendsto_const_mul_atBot_of_neg (hneg i)).mpr (tendsto_pow_atTop (by decide))
        simpa only [mul_zero, Function.comp_apply] using
          (Real.tendsto_exp_atBot.comp hquad).const_mul (w i)
      simpa only [f, Finset.sum_const_zero] using
        (tendsto_finsetSum Finset.univ (fun i _ => hterm i))
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp hf
