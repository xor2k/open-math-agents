import OMAStatements.S_mo_138619

open MeasureTheory ProbabilityTheory OMA.S_mo_138619
open scoped ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_138619.main := by
  intro Ω _ μ _ a ha hg hi
  have law (i : ℕ) : HasLaw (a i) (gaussianReal 0 1) μ :=
    ⟨(ha i).aemeasurable, hg i⟩
  have mean (i : ℕ) : ∫ x, a i x ∂μ = 0 :=
    (law i).integral_eq.trans integral_id_gaussianReal
  have sq (i : ℕ) : ∫ x, a i x ^ 2 ∂μ = 1 := by
    have h := (law i).variance_eq.trans variance_id_gaussianReal
    rw [variance_eq_integral (ha i).aemeasurable] at h
    simpa [mean] using h
  have isq (i : ℕ) : Integrable (fun x => a i x ^ 2) μ :=
    .of_integral_ne_zero (by rw [sq]; exact one_ne_zero)
  have ia (i : ℕ) : Integrable (a i) μ :=
    ((memLp_two_iff_integrable_sq (ha i).aestronglyMeasurable).2 (isq i)).integrable
      (by norm_num)
  let F (z : ℂ) (i : ℕ) (x : Ω) := (a i x : ℂ) * z ^ i
  have intF (z : ℂ) (i : ℕ) : Integrable (F z i) μ :=
    (ia i).ofReal.mul_const _
  have sumF (z : ℂ) (hz : ‖z‖ < 1) :
      Summable (fun i => ∫ x, ‖F z i x‖ ∂μ) := by
    convert! (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left
      (∫ x : ℝ, ‖x‖ ∂gaussianReal 0 1) using 1
    funext i
    simp only [F, norm_mul, Complex.norm_real, norm_pow, integral_mul_const]
    rw [← (law i).integral_comp (f := fun x => ‖x‖) (by fun_prop)]
    rfl
  have aeF : ∀ᵐ x ∂μ, ∀ z : ℂ, ‖z‖ < 1 → Summable (fun i => ‖F z i x‖) := by
    have h : ∀ᵐ x ∂μ, ∀ q : ℚ, ‖(q : ℂ)‖ < 1 →
        Summable (fun i => ‖F q i x‖) := by
      refine ae_all_iff.2 fun q => ae_all_iff.2 fun hq => ?_
      apply summable_norm_of_tsum_eLpNorm_ne_top (le_refl 1)
        (fun i => (intF q i).1)
      simp_rw [eLpNorm_one_eq_lintegral_enorm,
        ← ofReal_integral_norm_eq_lintegral_enorm (intF q _)]
      exact (sumF q hq).tsum_ofReal_ne_top
    filter_upwards [h] with x hx z hz
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hz
    have eq : ‖(q : ℂ)‖ = (q : ℝ) := by
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_of_nonneg
        ((norm_nonneg z).trans hq.le)]
    refine (hx q (eq ▸ hq')).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    simp only [F, norm_mul, norm_pow, eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq.le _) (norm_nonneg _)
  have moment (i j : ℕ) :
      ∫ x, a i x * a j x ∂μ = if i = j then 1 else 0 := by
    split
    · subst j
      simpa [pow_two] using sq i
    next h =>
      exact ((hi.indepFun h).integral_mul_eq_mul_integral (ia i).1 (ia j).1).trans
        (by simp [mean])
  have bound (i j : ℕ) (x : Ω) : ‖a i x * a j x‖ ≤ a i x ^ 2 + a j x ^ 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (a i x + a j x), sq_nonneg (a i x - a j x)]
  have ip (i j : ℕ) : Integrable (fun x => a i x * a j x) μ :=
    ((isq i).add (isq j)).mono' ((ha i).mul (ha j)).aestronglyMeasurable
      (Filter.Eventually.of_forall (bound i j))
  have kernel (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
      ∫ x, series a z x * series a w x ∂μ = (1 - z * w)⁻¹ := by
    let G (p : ℕ × ℕ) (x : Ω) :=
      ((a p.1 x * a p.2 x : ℝ) : ℂ) * (z ^ p.1 * w ^ p.2)
    have ig (p : ℕ × ℕ) : Integrable (G p) μ := (ip _ _).ofReal.mul_const _
    have sg : Summable (fun p => ∫ x, ‖G p x‖ ∂μ) := by
      have s := (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_of_nonneg
        (summable_geometric_of_lt_one (norm_nonneg w) hw)
        (fun i => pow_nonneg (norm_nonneg _) i) (fun i => pow_nonneg (norm_nonneg _) i)
      refine (s.mul_left (1 + 1)).of_nonneg_of_le
        (fun p => integral_nonneg fun x => norm_nonneg _) ?_
      rintro ⟨i,j⟩
      simp only [G, norm_mul, Complex.norm_real, norm_pow, integral_mul_const]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := integral_mono (ip i j).norm ((isq i).add (isq j)) (bound i j)
      simpa only [Pi.add_apply, integral_add (isq i) (isq j), sq, norm_mul] using h
    have e : (fun x => series a z x * series a w x) =ᵐ[μ] fun x => ∑' p, G p x := by
      filter_upwards [aeF] with x hx
      refine (tsum_mul_tsum_of_summable_norm (hx z hz) (hx w hw)).trans ?_
      apply tsum_congr
      intro p
      simp only [G, F, Complex.ofReal_mul]
      ring
    have h := hasSum_integral_of_summable_integral_norm ig sg
    rw [integral_congr_ae e, ← h.tsum_eq, h.summable.tsum_prod,
      ← tsum_geometric_of_norm_lt_one (show ‖z * w‖ < 1 by
        rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz hw.le)]
    apply tsum_congr
    intro i
    rw [tsum_eq_single i]
    · simp only [G, integral_mul_const, integral_complex_ofReal, moment]
      simp [mul_pow]
    · intro j hj
      simp only [G, integral_mul_const, integral_complex_ofReal, moment]
      simp [Ne.symm hj]
  have ck (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
      ∫ x, series a z x * conj (series a w x) ∂μ = (1 - z * conj w)⁻¹ := by
    simpa [series, Complex.conj_tsum] using kernel z (conj w) hz (by simpa)
  refine ⟨?_, ?_, fun z w hz hw => ⟨ck z w hz hw, kernel z w hz hw⟩⟩
  · filter_upwards [aeF] with x hx z hz using (hx z hz).of_norm
  intro z hz
  constructor
  · have h := ck z z hz hz
    rw [memLp_two_iff_integrable_sq_norm (by unfold series; fun_prop)]
    apply Integrable.of_integral_ne_zero
    intro he
    have hc (x : Ω) : series a z x * conj (series a z x) = ((‖series a z x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hc, integral_complex_ofReal, he] at h
    have lt : ‖z * conj z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hz hz.le
    have heq : z * conj z = 1 := by
      exact (sub_eq_zero.mp (inv_eq_zero.mp (by simpa only [Complex.ofReal_zero] using h.symm))).symm
    rw [heq, norm_one] at lt
    exact lt.ne rfl
  · refine (integral_tsum_of_summable_integral_norm (intF z) (sumF z hz)).symm.trans ?_
    simp [F, integral_mul_const, integral_complex_ofReal, mean]
