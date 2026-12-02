import OMAReductions.R_wp_regularity_of_solutions_of_euler_equations_R1
import Mathlib

open OMA.S_wp_regularity_of_solutions_of_euler_equations
open MeasureTheory Set
open scoped ContDiff Pointwise

-- adapted from `SITransport.div_scale` in proofs/wp-regularity-of-solutions-of-vlasov-maxwell-equations.R1.H1.R1.H3.lean
private lemma divergence_scale (f : Vec → Vec) (c : ℝ) (x : Vec) :
    divergence (fun y => c • f y) x = c * divergence f x := by
  unfold divergence
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change fderiv ℝ (c • (fun y => f y i)) x (EuclideanSpace.single i 1) = _
  rw [fderiv_const_smul_field]
  rfl

private lemma scaleInitial {u : Vec → Vec} (hu : InitialVelocityConditionDecay u) (c : ℝ) :
    InitialVelocityConditionDecay (fun x => c • u x) := by
  refine ⟨fun x => by rw [divergence_scale, hu.div_free x, mul_zero],
    hu.smooth.const_smul c, ?_⟩
  intro m K
  obtain ⟨C, hC⟩ := hu.decay m K
  refine ⟨‖c‖ * C, fun x => ?_⟩
  have hs : ContDiffAt ℝ (m : WithTop ℕ∞) u x :=
    (contDiff_infty.mp hu.smooth m).contDiffAt
  rw [iteratedFDeriv_const_smul_apply' hs, norm_smul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

private lemma normAttainsMax {u : Vec → Vec} (hu : InitialVelocityConditionDecay u)
    {a : Vec} (ha : u a ≠ 0) : ∃ z, ∀ x, ‖u x‖ ≤ ‖u z‖ := by
  have hpos : 0 < ‖u a‖ := norm_pos_iff.mpr ha
  obtain ⟨C, hC⟩ := hu.decay 0 1
  simp only [norm_iteratedFDeriv_zero, Real.rpow_one] at hC
  let R := max ‖a‖ (C / ‖u a‖)
  have haBall : a ∈ Metric.closedBall (0 : Vec) R := by
    simp [Metric.mem_closedBall, dist_zero_right, R]
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : Vec) R).exists_isMaxOn
    ⟨a, haBall⟩ hu.smooth.continuous.norm.continuousOn
  refine ⟨z, fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : Vec) R
  · exact hz hx
  · have hxR : R < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
    have hCx : C / ‖u a‖ ≤ 1 + ‖x‖ :=
      (le_max_right ‖a‖ (C / ‖u a‖)).trans (by linarith)
    have hbound : C / (1 + ‖x‖) ≤ ‖u a‖ := by
      apply (div_le_iff₀ (by positivity)).2
      simpa [mul_comm] using (div_le_iff₀ hpos).1 hCx
    exact (hC x).trans (hbound.trans (hz haBall))

-- adapted from `SITransport.DT` in proofs/wp-regularity-of-solutions-of-vlasov-maxwell-equations.R1.H1.R1.H3.lean
private lemma timeDerivative_scale (f : ℝ → Vec) {c : ℝ} (hc : 0 < c) (t : ℝ) :
    derivWithin (fun s => c • f (c * s)) (Ici 0) t =
      c ^ 2 • derivWithin f (Ici 0) (c * t) := by
  have hIci : c • (Ici (0 : ℝ)) = Ici 0 := by
    ext s
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact mul_nonneg hc.le hr
    · intro hs
      refine ⟨s / c, div_nonneg hs hc.le, ?_⟩
      change c * (s / c) = s
      field_simp
  change derivWithin (c • (fun s => f (c * s))) (Ici 0) t = _
  rw [derivWithin_const_smul_field, derivWithin_comp_mul_left, hIci, smul_smul, pow_two]

private lemma scaleSolution {u : Vec → Vec} {w : Vec → ℝ → Vec} {q : Vec → ℝ → ℝ}
    (hw : EulerGlobalSmoothSolution u w q) {c : ℝ} (hc : 0 < c) :
    EulerGlobalSmoothSolution (fun x => c • u x)
      (fun x t => c • w x (c * t)) (fun x t => c ^ 2 * q x (c * t)) := by
  let changeTime : Vec × ℝ → Vec × ℝ := fun z => (z.1, c * z.2)
  have hchange : ContDiff ℝ ∞ changeTime :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hdomain : MapsTo changeTime (univ ×ˢ Ici 0) (univ ×ˢ Ici 0) :=
    fun z hz => ⟨mem_univ _, mul_nonneg hc.le hz.2⟩
  constructor
  · intro x t ht
    have hEuler := hw.euler x (c * t) (mul_nonneg hc.le ht)
    have hgrad : gradient (fun y => c ^ 2 * q y (c * t)) x =
        c ^ 2 • gradient (fun y => q y (c * t)) x := by
      change gradient ((c ^ 2 : ℝ) • (fun y => q y (c * t))) x = _
      simp only [gradient, fderiv_const_smul_field, Pi.smul_apply, map_smul]
    change derivWithin (fun s => c • w x (c * s)) (Ici 0) t +
      fderiv ℝ (c • (fun y => w y (c * t))) x (c • w x (c * t)) =
        -gradient (fun y => c ^ 2 * q y (c * t)) x
    rw [timeDerivative_scale _ hc, fderiv_const_smul_field, hgrad]
    simp only [Pi.smul_apply, smul_apply, map_smul, smul_smul]
    rw [← pow_two, ← smul_add, hEuler, smul_neg]
  · intro x t ht
    rw [divergence_scale, hw.div_free x _ (mul_nonneg hc.le ht), mul_zero]
  · intro x
    rw [mul_zero, hw.initial_condition]
  · exact (hw.velocity_smooth.comp hchange.contDiffOn hdomain).const_smul c
  · exact (hw.pressure_smooth.comp hchange.contDiffOn hdomain).const_smul (c ^ 2)
  · intro t ht
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hc] using
      (hw.integrable (c * t) (mul_nonneg hc.le ht)).const_mul c
  · obtain ⟨E, hE⟩ := hw.globally_bounded_energy
    refine ⟨c ^ 2 * E, fun t ht => ?_⟩
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_pow, integral_const_mul]
    exact mul_lt_mul_of_pos_left (hE _ (mul_nonneg hc.le ht)) (by positivity)

private lemma zeroSolution :
    EulerGlobalSmoothSolution (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) := by
  constructor
  · intro x t ht
    simp [gradient_fun_const]
  · intro x t ht
    simp [divergence]
  · intro x
    rfl
  · exact contDiffOn_const
  · exact contDiffOn_const
  · intro t ht
    simp only [norm_zero]
    change MemLp (0 : Vec → ℝ) 2 (volume : Measure Vec)
    exact MemLp.zero
  · exact ⟨1, fun t ht => by simp⟩

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_euler_equations_R1.H1 := by
  intro solveNormalized u₀ hu₀
  by_cases hzero : ∀ x, u₀ x = 0
  · have heq : u₀ = fun _ => 0 := funext hzero
    rw [heq]
    exact ⟨_, _, zeroSolution⟩
  · push Not at hzero
    obtain ⟨a, ha⟩ := hzero
    obtain ⟨z, hz⟩ := normAttainsMax hu₀ ha
    let c := ‖u₀ z‖
    have hc : 0 < c := (norm_pos_iff.mpr ha).trans_le (hz a)
    have hnorm : ∀ x, ‖c⁻¹ • u₀ x‖ ≤ 1 := by
      intro x
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
      calc
        c⁻¹ * ‖u₀ x‖ ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left (hz x) (inv_nonneg.mpr hc.le)
        _ = 1 := inv_mul_cancel₀ hc.ne'
    have hunit : ‖c⁻¹ • u₀ z‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
      exact inv_mul_cancel₀ hc.ne'
    obtain ⟨w, q, hw⟩ := solveNormalized _ (scaleInitial hu₀ c⁻¹) hnorm ⟨z, hunit⟩
    have hrecover : (fun x => c • (c⁻¹ • u₀ x)) = u₀ := by
      funext x
      rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    have hscaled := scaleSolution hw hc
    rw [hrecover] at hscaled
    exact ⟨_, _, hscaled⟩
