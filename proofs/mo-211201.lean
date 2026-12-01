import OMAStatements.S_mo_211201

open MeasureTheory Filter Topology Set UnitAddTorus

noncomputable section

namespace OMA.S_mo_211201

private def phase (t : ℝ) : ℂ := Real.fourierChar t

private lemma continuous_phase : Continuous phase :=
  continuous_subtype_val.comp Real.continuous_fourierChar

/-- The cosine substitution gives the Fourier transform of the semicircle's projected density. -/
private lemma semicircle_decay :
    Tendsto (fun R : ℝ => ∫ θ in (0 : ℝ)..Real.pi, phase (R * Real.cos θ))
      atTop (𝓝 0) := by
  let s : Set ℝ := Real.cos '' Ioo 0 Real.pi
  let w : ℝ → ℂ := fun x => ((Real.sin (Real.arccos x) : ℝ) : ℂ)⁻¹
  have hs : MeasurableSet s :=
    measurableSet_Ioo.image_of_antitoneOn
      (Real.strictAntiOn_cos.antitoneOn.mono Ioo_subset_Icc_self)
  have h := (Real.tendsto_integral_exp_smul_cocompact (s.indicator w)).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
  refine h.congr fun R => ?_
  change (∫ x : ℝ, Real.fourierChar (-(x * -R)) • s.indicator w x) =
    ∫ θ in (0 : ℝ)..Real.pi, phase (R * Real.cos θ)
  have heq : (fun x : ℝ => Real.fourierChar (-(x * -R)) • s.indicator w x) =
      s.indicator (fun x => phase (R * x) * w x) := by
    funext x
    by_cases hx : x ∈ s
    · simp [hx, Circle.smul_def, smul_eq_mul, phase, mul_comm x R]
    · simp [hx]
  rw [heq, integral_indicator hs, intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo]
  change (∫ x in Real.cos '' Ioo (0 : ℝ) Real.pi, phase (R * x) * w x) = _
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (f' := fun θ => -Real.sin θ) (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
    (Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self)]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hsin' : (↑(Real.sin θ) : ℂ) ≠ 0 := by exact_mod_cast hsin.ne'
  dsimp only [w]
  rw [Real.arccos_cos hθ.1.le hθ.2.le, abs_neg, abs_of_pos hsin, Complex.real_smul]
  field_simp

private lemma cosine_decay :
    Tendsto (fun R : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), phase (R * Real.cos θ))
      atTop (𝓝 0) := by
  simpa only [add_zero] using (semicircle_decay.add semicircle_decay).congr (fun R => by
    let g : ℝ → ℂ := fun θ => phase (R * Real.cos θ)
    have hg : Continuous g := continuous_phase.comp (continuous_const.mul Real.continuous_cos)
    have hreflect : (∫ θ in Real.pi..(2 * Real.pi), g θ) = ∫ θ in (0 : ℝ)..Real.pi, g θ := by
      have h := intervalIntegral.integral_comp_sub_left g (a := 0) (b := Real.pi)
        (2 * Real.pi)
      have he : (fun θ => g (2 * Real.pi - θ)) = g := by
        funext θ
        simp [g, Real.cos_two_pi_sub]
      rw [he] at h
      simpa only [sub_zero, two_mul, add_sub_cancel_right] using h.symm
    change (∫ θ in (0 : ℝ)..Real.pi, g θ) + (∫ θ in (0 : ℝ)..Real.pi, g θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 Real.pi) (hg.intervalIntegrable Real.pi (2 * Real.pi)), hreflect])

private lemma linear_phase_decay (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    Tendsto (fun R : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
      phase (R * (a * Real.cos θ + b * Real.sin θ))) atTop (𝓝 0) := by
  let z : ℂ := ⟨a, b⟩
  have hz : z ≠ 0 := by
    intro h
    exact hab.elim
      (fun ha => ha (congrArg Complex.re h))
      (fun hb => hb (congrArg Complex.im h))
  have hc : Tendsto (fun R : ℝ => R * ‖z‖) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos (norm_pos_iff.mpr hz)).2 tendsto_id
  refine (cosine_decay.comp hc).congr fun R => ?_
  let g : ℝ → ℂ := fun θ => phase (R * ‖z‖ * Real.cos θ)
  have hp : Function.Periodic g (2 * Real.pi) := fun θ => by
    simp [g, Real.cos_add_two_pi]
  have hshift : (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ - z.arg) := by
    rw [intervalIntegral.integral_comp_sub_right]
    simpa only [zero_add, zero_sub, sub_eq_add_neg, add_comm (2 * Real.pi)] using
      hp.intervalIntegral_add_eq 0 (-z.arg)
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = _
  rw [hshift]
  apply intervalIntegral.integral_congr
  intro θ _
  change phase (R * ‖z‖ * Real.cos (θ - z.arg)) =
    phase (R * (a * Real.cos θ + b * Real.sin θ))
  congr 1
  rw [Real.cos_sub]
  calc
    R * ‖z‖ * (Real.cos θ * Real.cos z.arg + Real.sin θ * Real.sin z.arg) =
        R * (Real.cos θ * (‖z‖ * Real.cos z.arg) + Real.sin θ * (‖z‖ * Real.sin z.arg)) := by ring
    _ = R * (a * Real.cos θ + b * Real.sin θ) := by
      rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      change R * (Real.cos θ * a + Real.sin θ * b) = _
      ring

private def point (c : Fin 2 → ℝ) (R θ : ℝ) : UnitAddTorus (Fin 2) :=
  fun i => ((c i + R * ![Real.cos θ, Real.sin θ] i : ℝ) : UnitAddCircle)

private lemma continuous_point (c : Fin 2 → ℝ) (R : ℝ) : Continuous (point c R) := by
  refine continuous_pi fun i => (AddCircle.continuous_mk' 1).comp ?_
  fin_cases i
  · change Continuous (fun θ => c 0 + R * Real.cos θ)
    fun_prop
  · change Continuous (fun θ => c 1 + R * Real.sin θ)
    fun_prop

private def average (c : Fin 2 → ℝ) (R : ℝ) : C(UnitAddTorus (Fin 2), ℂ) →ₗ[ℂ] ℂ where
  toFun f := (↑((2 * Real.pi)⁻¹) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (point c R θ)
  map_add' f g := by
    have hf : IntervalIntegrable (fun θ => f (point c R θ)) volume 0 (2 * Real.pi) :=
      (f.continuous.comp (continuous_point c R)).intervalIntegrable 0 (2 * Real.pi)
    have hg : IntervalIntegrable (fun θ => g (point c R θ)) volume 0 (2 * Real.pi) :=
      (g.continuous.comp (continuous_point c R)).intervalIntegrable 0 (2 * Real.pi)
    simp only [ContinuousMap.add_apply, intervalIntegral.integral_add hf hg, mul_add]
  map_smul' a f := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul,
      RingHom.id_apply]
    ring

private lemma average_apply (c : Fin 2 → ℝ) (R : ℝ) (f : C(UnitAddTorus (Fin 2), ℂ)) :
    average c R f =
      (↑((2 * Real.pi)⁻¹) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (point c R θ) := rfl

private def haarIntegral : C(UnitAddTorus (Fin 2), ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f x
  map_add' f g := by
    exact integral_add
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' a f := integral_smul a f

private lemma haarIntegral_apply (f : C(UnitAddTorus (Fin 2), ℂ)) :
    haarIntegral f = ∫ x, f x := rfl

private lemma torus_volume :
    (volume : Measure (UnitAddTorus (Fin 2))) =
      Measure.pi (fun _ : Fin 2 => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  change Measure.pi (fun _ : Fin 2 => (volume : Measure UnitAddCircle)) = _
  congr 1
  funext i
  simp [volume, AddCircle.haarAddCircle]

/-- adapted from `integral_mFourier` in MultivariableMahlerMeasure.lawton_multivariable_mahler_measure_limit.lean -/
private lemma haar_character (k : Fin 2 → ℤ) :
    (∫ x : UnitAddTorus (Fin 2), mFourier k x) = if k = 0 then 1 else 0 := by
  rw [torus_volume]
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2))) 0 k
  simpa only [ContinuousMap.inner_toLp, ← mFourier_neg, ← mFourier_add, neg_zero,
    add_zero, eq_comm] using! h.symm

private lemma character_point (k : Fin 2 → ℤ) (c : Fin 2 → ℝ) (R θ : ℝ) :
    mFourier k (point c R θ) =
      phase ((k 0 : ℝ) * c 0 + (k 1 : ℝ) * c 1) *
        phase (R * ((k 0 : ℝ) * Real.cos θ + (k 1 : ℝ) * Real.sin θ)) := by
  simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, point, fourier_coe_apply,
    Complex.ofReal_one, div_one, Matrix.cons_val_zero, Matrix.cons_val_one, phase,
    Real.fourierChar_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma character_average (c : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    Tendsto (fun R => average c R (mFourier k)) atTop (𝓝 (haarIntegral (mFourier k))) := by
  rw [haarIntegral_apply, haar_character]
  by_cases hk : k = 0
  · subst k
    have hperiod : (2 * Real.pi) ≠ 0 := by positivity
    have he : (fun R => average c R (mFourier 0)) = fun _ => (1 : ℂ) := by
      funext R
      simp only [average_apply, mFourier_zero, ContinuousMap.one_apply, intervalIntegral.integral_const,
        sub_zero, Complex.real_smul, mul_one, ← Complex.ofReal_mul]
      rw [inv_mul_cancel₀ hperiod, Complex.ofReal_one]
    simp [he]
  · rw [if_neg hk]
    have hk' : (k 0 : ℝ) ≠ 0 ∨ (k 1 : ℝ) ≠ 0 := by
      by_contra! h
      apply hk
      funext i
      fin_cases i
      · exact_mod_cast h.1
      · exact_mod_cast h.2
    have h := (linear_phase_decay (k 0 : ℝ) (k 1 : ℝ) hk').const_mul
      (phase ((k 0 : ℝ) * c 0 + (k 1 : ℝ) * c 1)) |>.const_mul
      ((↑((2 * Real.pi)⁻¹) : ℂ))
    convert h using 1
    · funext R
      simp only [average_apply, character_point, intervalIntegral.integral_const_mul]
    · simp

private lemma norm_average_le (c : Fin 2 → ℝ) (R : ℝ) (f : C(UnitAddTorus (Fin 2), ℂ)) :
    ‖average c R f‖ ≤ ‖f‖ := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [average_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * (‖f‖ * |2 * Real.pi - 0|) :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (fun θ _ => f.norm_coe_le_norm (point c R θ))) (inv_nonneg.mpr hp.le)
    _ = ‖f‖ := by rw [sub_zero, abs_of_pos hp, mul_left_comm, inv_mul_cancel₀ hp.ne', mul_one]

private lemma norm_haarIntegral_le (f : C(UnitAddTorus (Fin 2), ℂ)) :
    ‖haarIntegral f‖ ≤ ‖f‖ := by
  let : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) := by
    rw [torus_volume]
    infer_instance
  simpa only [haarIntegral_apply, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus (Fin 2))))
      (ae_of_all _ f.norm_coe_le_norm))

/-- adapted from `continuous_integral_limit` in MultivariableMahlerMeasure.lawton_multivariable_mahler_measure_limit.lean -/
private lemma average_tendsto (c : Fin 2 → ℝ) (f : C(UnitAddTorus (Fin 2), ℂ)) :
    Tendsto (fun R => average c R f) atTop (𝓝 (haarIntegral f)) := by
  let S := Submodule.span ℂ (range (mFourier (d := Fin 2)))
  have hspan (g : C(UnitAddTorus (Fin 2), ℂ)) (hg : g ∈ S) :
      Tendsto (fun R => average c R g) atTop (𝓝 (haarIntegral g)) := by
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      exact character_average c k
    | zero => simp
    | add g h _ _ hg hh =>
      simpa only [map_add] using hg.add hh
    | smul a g _ hg =>
      simpa only [map_smul, smul_eq_mul] using hg.const_mul a
  have hclose : f ∈ closure (S : Set C(UnitAddTorus (Fin 2), ℂ)) := by
    change f ∈ S.topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hclose (ε / 3) (by positivity)
  filter_upwards [(Metric.tendsto_nhds.mp (hspan g hg)) (ε / 3) (by positivity)] with R hR
  have hleft : dist (average c R f) (average c R g) ≤ dist f g := by
    simp only [dist_eq_norm, ← map_sub]
    exact norm_average_le c R (f - g)
  have hright : dist (haarIntegral g) (haarIntegral f) ≤ dist f g := by
    rw [dist_comm (haarIntegral g), dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_haarIntegral_le (f - g)
  calc
    dist (average c R f) (haarIntegral f) ≤
        dist (average c R f) (average c R g) +
          dist (average c R g) (haarIntegral g) + dist (haarIntegral g) (haarIntegral f) :=
      dist_triangle4 _ _ _ _
    _ < ε := by linarith

end OMA.S_mo_211201

open OMA.S_mo_211201 in
theorem OMA.solution : type_of% @OMA.S_mo_211201.main := by
  intro f hf c
  let g : C(UnitAddTorus (Fin 2), ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp hf⟩
  apply tendsto_ofReal_iff.mp
  have h := average_tendsto c g
  simp only [haarIntegral_apply, average_apply] at h
  change Tendsto (fun R =>
    (↑((2 * Real.pi)⁻¹) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (f (point c R θ) : ℂ))
    atTop (𝓝 (∫ x, (f x : ℂ))) at h
  simpa only [intervalIntegral.integral_ofReal, integral_complex_ofReal, ← Complex.ofReal_mul]
    using! h
