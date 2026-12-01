import OMAStatements.S_mo_23404

open MeasureTheory Set OMA.S_mo_23404
open scoped ENNReal

namespace OMA.Mo23404

private theorem marginal_pow {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : MeasurePreserving X μ uniform) (n : ℕ) :
    Integrable (fun w => X w ^ n) μ ∧
      (∫ w, X w ^ n ∂μ) = (2 : ℝ)⁻¹ * (1 ^ (n + 1) - (-1) ^ (n + 1)) / (n + 1) := by
  have h : IntegrableOn (fun x : ℝ => x ^ n) (Ioc (-1) 1) volume :=
    (continuous_id.pow n).integrableOn_Ioc
  have hn : Integrable (fun x : ℝ => x ^ n) uniform :=
    h.integrable.smul_measure (by finiteness)
  refine ⟨hX.integrable_comp_of_integrable hn, ?_⟩
  calc
    (∫ w, X w ^ n ∂μ) = ∫ x : ℝ, x ^ n ∂uniform := by
      rw [← hX.map_eq]
      exact (integral_map_of_stronglyMeasurable hX.measurable
        (continuous_id.pow n).stronglyMeasurable).symm
    _ = _ := by
      rw [uniform, integral_smul_measure,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_pow, ENNReal.toReal_inv]
      simp [mul_div_assoc]

private theorem shifted_sq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MeasurePreserving X μ uniform) (a : ℝ) :
    Integrable (fun w => (a - X w) ^ 2) μ ∧
      (∫ w, (a - X w) ^ 2 ∂μ) = a ^ 2 + 1 / 3 := by
  obtain ⟨h₁, e₁⟩ : Integrable X μ ∧ (∫ w, X w ∂μ) = 0 := by
    simpa using marginal_pow hX 1
  obtain ⟨h₂, e₂⟩ : Integrable (fun w => X w ^ 2) μ ∧ (∫ w, X w ^ 2 ∂μ) = 1 / 3 := by
    convert marginal_pow hX 2 using 1
    norm_num
  have hc : Integrable (fun _ : Ω => a ^ 2) μ := integrable_const _
  have hx := h₁.const_mul (2 * a)
  have he : (fun w => (a - X w) ^ 2) = fun w => a ^ 2 - (2 * a) * X w + X w ^ 2 := by
    funext w
    ring
  rw [he]
  refine ⟨(hc.sub hx).add h₂, ?_⟩
  have hsub : Integrable (fun w => a ^ 2 - (2 * a) * X w) μ := hc.sub hx
  rw [integral_add hsub h₂, integral_sub hc hx, integral_const, integral_const_mul, e₁, e₂]
  simp

end OMA.Mo23404

open OMA.Mo23404

theorem OMA.solution : type_of% @OMA.S_mo_23404.main := by
  classical
  intro Ω _ μ _ k m known target U hU
  let V := fun w => differences known target (U w)
  let v := differences known target 0
  change ‖v‖ ≤ (∫ w, ‖V w‖ ∂μ) ∧
    (∫ w, ‖V w‖ ∂μ) ≤ Real.sqrt (‖v‖ ^ 2 + (m : ℝ) / 3)
  have hV : Measurable V := by
    refine (WithLp.measurable_toLp 2 ((Fin k ⊕ Fin m) → ℝ)).comp (measurable_pi_lambda _ ?_)
    intro i
    cases i with
    | inl i => exact measurable_const
    | inr i => exact measurable_const.sub (hU i).measurable
  have hshift (i : Fin m) := shifted_sq (hU i) (target i)
  have hsq (i : Fin k ⊕ Fin m) : Integrable (fun w => (V w i) ^ 2) μ := by
    cases i with
    | inl i =>
      change Integrable (fun _ : Ω => known i ^ 2) μ
      exact integrable_const _
    | inr i => exact (hshift i).1
  have hsqV : Integrable (fun w => ‖V w‖ ^ 2) μ := by
    simpa only [EuclideanSpace.real_norm_sq_eq] using
      (integrable_finsetSum Finset.univ (fun i _ => hsq i))
  have hVint : Integrable V μ :=
    ((memLp_two_iff_integrable_sq_norm hV.aestronglyMeasurable).2 hsqV).integrable
      (by norm_num)
  have hmean : (∫ w, V w ∂μ) = v := by
    ext i
    let P : EuclideanSpace ℝ (Fin k ⊕ Fin m) →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
    change P (∫ w, V w ∂μ) = _
    rw [← P.integral_comp_comm hVint]
    cases i with
    | inl i =>
      change (∫ _ : Ω, known i ∂μ) = known i
      simp
    | inr i =>
      change (∫ w, target i - U w i ∂μ) = target i - 0
      obtain ⟨hi, ei⟩ : Integrable (fun w => U w i) μ ∧ (∫ w, U w i ∂μ) = 0 := by
        simpa using marginal_pow (hU i) 1
      rw [integral_sub (integrable_const _) hi, ei]
      simp
  have hsecond : (∫ w, ‖V w‖ ^ 2 ∂μ) = ‖v‖ ^ 2 + (m : ℝ) / 3 := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum Finset.univ (fun i _ => hsq i), Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    have hknown (i : Fin k) : (∫ w, (V w (Sum.inl i)) ^ 2 ∂μ) = known i ^ 2 := by
      change (∫ _ : Ω, known i ^ 2 ∂μ) = _
      simp
    have hmissing (i : Fin m) : (∫ w, (V w (Sum.inr i)) ^ 2 ∂μ) = target i ^ 2 + 1 / 3 :=
      (hshift i).2
    simp only [hknown, hmissing, v, differences, PiLp.toLp_apply, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, sub_zero, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← add_assoc]
    ring
  constructor
  · rw [← hmean]
    exact norm_integral_le_integral_norm V
  · apply Real.le_sqrt_of_sq_le
    rw [← hsecond]
    exact (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (by fun_prop) isClosed_Ici
      (Filter.Eventually.of_forall fun w => norm_nonneg (V w)) hVint.norm hsqV
