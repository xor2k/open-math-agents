import OMAStatements.S_mo_210817
open OMA.S_mo_210817
open MeasureTheory Set

private lemma chirp_norm (t : ℝ) : ‖chirp t‖ = 1 := by
  rw [chirp, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im, pow_two]

private lemma chirp_kernel (x y : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * chirp (x+y) * test y =
      (Icc (1 : ℝ) 2).indicator (fun _ => chirp x) y := by
  by_cases hy : y ∈ Icc (1 : ℝ) 2
  · simp only [test, indicator_of_mem hy, chirp]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp [test, indicator_of_notMem hy]

theorem OMA.solution : type_of% @OMA.S_mo_210817.main := by
  intro p q b hp hpq hb hbp β hβ
  have hc : Continuous chirp := by
    unfold chirp
    fun_prop
  have ht : Measurable test := by
    unfold test
    apply Measurable.indicator _ measurableSet_Icc
    fun_prop
  have hw : Integrable (fun y : ℝ => ‖test y‖ ^ p * |y| ^ (b*p)) := by
    have he : (fun y : ℝ => ‖test y‖ ^ p * |y| ^ (b*p)) =
        (Icc (1 : ℝ) 2).indicator (fun y : ℝ => |y| ^ (b*p)) := by
      funext y
      by_cases hy : y ∈ Icc (1 : ℝ) 2
      · have hn : ‖Complex.exp (-Complex.I * (y : ℂ)^2 / 2)‖ = 1 := by
          rw [Complex.norm_exp]
          simp [Complex.mul_re, Complex.mul_im, pow_two]
        simp only [test, indicator_of_mem hy, hn, Real.one_rpow, one_mul]
      · simp [test, hy, Real.zero_rpow (ne_of_gt (show 0 < p by linarith))]
    rw [he, integrable_indicator_iff measurableSet_Icc]
    have hcont : ContinuousOn (fun y : ℝ => |y| ^ (b*p)) (Icc 1 2) := by
      apply ContinuousOn.rpow continuous_abs.continuousOn continuousOn_const
      intro y hy
      exact Or.inl (ne_of_gt (abs_pos.mpr (ne_of_gt (zero_lt_one.trans_le hy.1))))
    exact hcont.integrableOn_Icc
  have hk (x : ℝ) :
      Integrable (fun y : ℝ => Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) * chirp (x+y) * test y) := by
    simp_rw [chirp_kernel]
    rw [integrable_indicator_iff measurableSet_Icc]
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ => chirp x) (Icc 1 2)).integrableOn_Icc
  have hn (x : ℝ) : ‖transform chirp test x‖ = 1 := by
    unfold transform
    simp_rw [chirp_kernel]
    rw [integral_indicator measurableSet_Icc, setIntegral_const]
    norm_num [Measure.real, Real.volume_Icc, chirp_norm]
  refine ⟨⟨hc, chirp_norm⟩, ht, hw, hk, hn, ?_⟩
  intro hi
  simp only [hn, Real.one_rpow, one_mul] at hi
  have hh : IntegrableOn (fun x : ℝ => x ^ (β*q)) (Ioi 1) :=
    hi.integrableOn.congr_fun (fun x hx => by
      change |x| ^ (β*q) = x ^ (β*q)
      rw [abs_of_pos (zero_lt_one.trans hx)]) measurableSet_Ioi
  have hq : 0 < q := by linarith
  have hp0 : p ≠ 0 := by linarith
  have hA : 0 < 1 - 1/p - b := by
    rwa [sub_div, div_self hp0, ← sub_pos] at hbp
  have hB : β*q = (1 - 1/p - b)*q - 1 := by
    dsimp [β]
    rw [show 1 - 1/p - 1/q - b = (1 - 1/p - b) - 1/q by ring,
      sub_mul, div_mul_cancel₀ _ hq.ne']
  have hlt : β*q < -1 := (integrableOn_Ioi_rpow_iff (s := β*q) zero_lt_one).mp hh
  linarith [mul_pos hA hq]
