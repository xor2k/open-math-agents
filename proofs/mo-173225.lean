import OMAStatements.S_mo_173225

/-!
At zero drag and unit gravity, a trajectory with scaled total thrust `C` has altitude
at most `C * t - t ^ 2 / 2 ≤ C ^ 2 / 2`. Exponentially decaying thrust with fuel mass
`A / (A + 1)` gives altitude `A * exp (-1) - 1 / 2` at time one.
-/

open OMA.S_mo_173225 MeasureTheory Set Filter
open scoped Interval

private theorem integral_eq_sub_of_ae_deriv {y d : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hy : AbsolutelyContinuousOnInterval y 0 T)
    (hd : ∀ᵐ t ∂(volume.restrict (Ici 0)), HasDerivAt y (d t) t) :
    (∫ t in 0..T, d t) = y T - y 0 := by
  rw [← hy.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae_restrict
  apply ae_restrict_of_ae_restrict_of_subset (t := Ici (0 : ℝ))
  · rw [uIoc_of_le hT]
    exact fun _ ht => ht.1.le
  · filter_upwards [hd] with t ht
    exact ht.deriv.symm

private theorem zeroDrag_bddAbove {f x v : ℝ → ℝ} (hf : AdmissibleThrust f)
    (h : IsRocketTrajectory 1 (fun _ => 0) f x v) : BddAbove (x '' Ici 0) := by
  obtain ⟨hf_nonneg, hf_int, hf_weight⟩ := hf
  obtain ⟨hx0, hv0, hac, hderiv⟩ := h
  let C := (∫ t in Ici 0, f t) / fuelWeight f
  have hv_deriv : ∀ᵐ t ∂(volume.restrict (Ici 0)),
      HasDerivAt v (f t / fuelWeight f - 1) t := by
    filter_upwards [hderiv] with t ht
    simpa only [mul_zero, sub_zero] using ht.2
  have hv_le (T : ℝ) (hT : 0 ≤ T) : v T ≤ C - T := by
    have hsub : Ioc (0 : ℝ) T ⊆ Ici 0 := fun _ ht => ht.1.le
    have hf_interval : IntervalIntegrable f volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (hf_int.mono_set hsub)
    have hf_le : (∫ t in 0..T, f t) ≤ ∫ t in Ici 0, f t := by
      rw [intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set hf_int (ae_of_all _ hf_nonneg) hsub.eventuallyLE
    have hvel := integral_eq_sub_of_ae_deriv hT (hac T hT).2 hv_deriv
    rw [hv0, sub_zero,
      intervalIntegral.integral_sub (hf_interval.div_const _) intervalIntegrable_const,
      intervalIntegral.integral_div, integral_one] at hvel
    rw [← hvel, sub_zero]
    exact sub_le_sub_right (div_le_div_of_nonneg_right hf_le hf_weight.le) _
  refine ⟨C ^ 2 / 2, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  have hT' : 0 ≤ T := hT
  have hx_eq := integral_eq_sub_of_ae_deriv hT' (hac T hT').1
    (hderiv.mono fun _ ht => ht.1)
  have hv_int : IntervalIntegrable v volume 0 T := (hac T hT').2.continuousOn.intervalIntegrable
  have hlin : Continuous (fun t : ℝ => C - t) := by fun_prop
  have hcompare := intervalIntegral.integral_mono_on hT' hv_int (hlin.intervalIntegrable 0 T)
    fun t ht => hv_le t ht.1
  have hlinear_integral : (∫ t in 0..T, C - t) = C * T - T ^ 2 / 2 := by
    have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 T :=
      continuous_id.intervalIntegrable 0 T
    rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
      intervalIntegral.integral_const, integral_id]
    simp only [sub_zero, smul_eq_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    ring
  rw [hx0, sub_zero] at hx_eq
  rw [hx_eq, hlinear_integral] at hcompare
  change x T ≤ C ^ 2 / 2
  nlinarith [sq_nonneg (T - C)]

private theorem zeroDrag_high_trajectory (B : ℝ) :
    ∃ (f x v : ℝ → ℝ), AdmissibleThrust f ∧
      IsRocketTrajectory 1 (fun _ => 0) f x v ∧ B < x 1 := by
  let A := (max B 0 + 1) / Real.exp (-1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hA1 : A + 1 ≠ 0 := by positivity
  let f (t : ℝ) := (A / (A + 1)) * Real.exp (-t)
  let x (t : ℝ) := A * (t + Real.exp (-t) - 1) - t ^ 2 / 2
  let v (t : ℝ) := A * (1 - Real.exp (-t)) - t
  have hweight : fuelWeight f = 1 / (A + 1) := by
    unfold fuelWeight f
    rw [MeasureTheory.integral_const_mul, integral_Ici_eq_integral_Ioi,
      integral_exp_neg_Ioi_zero, mul_one]
    field_simp
    ring
  refine ⟨f, x, v, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    dsimp [f]
    positivity
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_neg_Ioi 0).const_mul _
  · rw [hweight]
    positivity
  · simp [x]
  · simp [v]
  · intro T _
    have hx : ContDiff ℝ 1 x := by dsimp [x]; fun_prop
    have hv : ContDiff ℝ 1 v := by dsimp [v]; fun_prop
    exact ⟨hx.contDiffOn.absolutelyContinuousOnInterval,
      hv.contDiffOn.absolutelyContinuousOnInterval⟩
  · apply ae_of_all
    intro t
    have ht := hasDerivAt_id t
    have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using
        (Real.hasDerivAt_exp (-t)).comp t ht.neg
    constructor
    · let d := A * (1 + -Real.exp (-t)) - (((2 : ℕ) : ℝ) * t ^ (2 - 1 : ℕ) * 1) / 2
      have hd : HasDerivAt x d t :=
        (((ht.add he).sub_const 1).const_mul A).sub ((ht.pow 2).div_const 2)
      have hvalue : d = v t := by
        dsimp only [d, v]
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
        ring
      simpa only [hvalue] using hd
    · have hd : HasDerivAt v (A * -(-Real.exp (-t)) - 1) t :=
        ((he.const_sub 1).const_mul A).sub ht
      have hforce : f t / fuelWeight f = A * Real.exp (-t) := by
        rw [hweight]
        dsimp only [f]
        field_simp
      simpa only [mul_zero, sub_zero, hforce, neg_neg] using hd
  · have hscale : A * Real.exp (-1) = max B 0 + 1 :=
      div_mul_cancel₀ _ (Real.exp_ne_zero _)
    have hvalue : x 1 = A * Real.exp (-1) - 1 / 2 := by simp [x]
    rw [hvalue, hscale]
    linarith [le_max_left B 0]

private theorem peak_eq_of_bddAbove {x : ℝ → ℝ} (h : BddAbove (x '' Ici 0)) :
    peak x = ((sSup (x '' Ici 0) : ℝ) : WithTop ℝ) := by
  unfold peak
  rw [show Classical.dec (BddAbove (x '' Ici 0)) = isTrue h from Subsingleton.elim _ _]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173225.main) := by
  intro h
  obtain ⟨f, hf, x, v, htraj, hmax⟩ :=
    h 1 (fun _ => 0) zero_lt_one contDiffOn_const
  have hbdd := zeroDrag_bddAbove hf htraj
  let B := sSup (x '' Ici 0)
  obtain ⟨f', x', v', hf', htraj', hhigh⟩ := zeroDrag_high_trajectory B
  have hbdd' := zeroDrag_bddAbove hf' htraj'
  have hle := hmax f' hf' x' v' htraj'
  rw [peak_eq_of_bddAbove hbdd', peak_eq_of_bddAbove hbdd, WithTop.coe_le_coe] at hle
  have hmem : x' 1 ∈ x' '' Ici 0 := ⟨1, (zero_le_one : (0 : ℝ) ≤ 1), rfl⟩
  exact hhigh.not_ge ((le_csSup hbdd' hmem).trans hle)
