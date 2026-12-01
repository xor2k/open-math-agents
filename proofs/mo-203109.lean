import OMAStatements.S_mo_203109

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.P_mo_203109

open OMA.S_mo_203109

private abbrev Plane := Fin 2 → ℝ

private def circle : Set Plane := {v | v 0 ^ 2 + v 1 ^ 2 = 1}

-- adapted from `isCompact_Surf` in proofs/mo-266811.lean
private lemma circle_compact : IsCompact circle := by
  have hclosed : IsClosed circle := isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset hclosed ?_
  intro v hv
  change v 0 ^ 2 + v 1 ^ 2 = 1 at hv
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hsquare : v i ^ 2 ≤ 1 := by
    fin_cases i
    · change v 0 ^ 2 ≤ 1
      nlinarith [sq_nonneg (v 1)]
    · change v 1 ^ 2 ≤ 1
      nlinarith [sq_nonneg (v 0)]
  rwa [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow]

private noncomputable def runningCost (x : Plane) (_ : Plane) : ℝ := min ‖x‖ 1

private lemma runningCost_nonneg (x u : Plane) : 0 ≤ runningCost x u :=
  le_min (norm_nonneg _) zero_le_one

private noncomputable def rotatingControl (ω t : ℝ) : Plane :=
  ![Real.cos (ω * t), Real.sin (ω * t)]

private noncomputable def orbit (ω t : ℝ) : Plane :=
  ![Real.sin (ω * t) / ω, (1 - Real.cos (ω * t)) / ω]

private lemma rotatingControl_continuous (ω : ℝ) : Continuous (rotatingControl ω) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [rotatingControl] <;> fun_prop

private lemma orbit_deriv {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (orbit ω) (rotatingControl ω t) t := by
  have hmul : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun s => Real.sin (ω * s) / ω) (Real.cos (ω * t)) t
    exact (((Real.hasDerivAt_sin (ω * t)).comp t hmul).div_const ω).congr_deriv
      (mul_div_cancel_right₀ _ hω)
  · change HasDerivAt (fun s => (1 - Real.cos (ω * s)) / ω) (Real.sin (ω * t)) t
    have hcos := (Real.hasDerivAt_cos (ω * t)).comp t hmul
    refine ((HasDerivAt.const_sub 1 hcos).div_const ω).congr_deriv ?_
    rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hω]

private lemma orbit_bound {ω : ℝ} (hω : 0 < ω) (t : ℝ) : ‖orbit ω t‖ ≤ 2 / ω := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · change |Real.sin (ω * t) / ω| ≤ 2 / ω
    rw [abs_div, abs_of_pos hω]
    exact div_le_div_of_nonneg_right ((Real.abs_sin_le_one _).trans (by norm_num)) hω.le
  · change |(1 - Real.cos (ω * t)) / ω| ≤ 2 / ω
    rw [abs_div, abs_of_pos hω, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (ω * t)]) hω.le

private lemma rotating_admissible {n : ℕ} (hn : 0 < n) :
    Admissible 2 2 1 0 0 circle (fun _ v => v)
      (rotatingControl (n * (2 * Real.pi))) (orbit (n * (2 * Real.pi))) := by
  let ω : ℝ := n * (2 * Real.pi)
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hu := rotatingControl_continuous ω
  have hstart : orbit ω 0 = 0 := by
    ext i
    fin_cases i <;> simp [orbit]
  have hsin : Real.sin ω = 0 := by
    rw [show ω = ((↑(n * 2) : ℝ) * Real.pi) by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  have hcos : Real.cos ω = 1 := Real.cos_nat_mul_two_pi n
  change Admissible 2 2 1 0 0 circle (fun _ v => v) (rotatingControl ω) (orbit ω)
  refine ⟨hu.measurable, ?_, hu.intervalIntegrable 0 1, ?_, ?_⟩
  · intro t _
    change Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2 = 1
    rw [add_comm, Real.sin_sq_add_cos_sq]
  · intro t _
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => orbit_deriv hω.ne' s) (hu.intervalIntegrable 0 t)
    simp [hFTC, hstart]
  · ext i
    fin_cases i <;> simp [orbit, hsin, hcos]

private lemma rotating_cost_bound {ω : ℝ} (hω : 0 < ω) :
    cost 2 2 1 runningCost (rotatingControl ω) (orbit ω) ≤ 2 / ω := by
  have hOrbit : Continuous (orbit ω) := continuous_iff_continuousAt.mpr
    fun t => (orbit_deriv hω.ne' t).continuousAt
  have hCost : Continuous (fun t => min ‖orbit ω t‖ (1 : ℝ)) :=
    hOrbit.norm.min continuous_const
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1)
    zero_le_one (hCost.intervalIntegrable 0 1) (intervalIntegrable_const (c := 2 / ω))
    (fun t _ => (min_le_left _ _).trans (orbit_bound hω t))
  simpa [cost, runningCost, intervalIntegral.integral_const] using h

/-- A trajectory that vanishes on the interval has zero velocity almost everywhere. -/
private lemma admissible_cost_pos {u x : ℝ → Plane}
    (h : Admissible 2 2 1 0 0 circle (fun _ v => v) u x) :
    0 < cost 2 2 1 runningCost u x := by
  obtain ⟨_, hu_mem, hu_int, hx_eq, _⟩ := h
  have htraj : ∀ t ∈ Icc (0 : ℝ) 1, x t = ∫ s in (0 : ℝ)..t, u s := by
    intro t ht
    simpa using hx_eq t ht
  have hx_ne : ∃ t ∈ Icc (0 : ℝ) 1, x t ≠ 0 := by
    by_contra! hz
    have hnull : ∀ᵐ t : ℝ, t ∉ Ioo (0 : ℝ) 1 := by
      filter_upwards [hu_int.ae_hasDerivAt_integral] with t hd ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hd' := hd (by simpa [uIcc_of_le zero_le_one] using ht') 0 left_mem_uIcc
      have hloc : (fun b => ∫ s in (0 : ℝ)..b, u s) =ᶠ[𝓝 t] fun _ => (0 : Plane) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with b hb
        have hb' : b ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hb
        exact (htraj b hb').symm.trans (hz b hb')
      have hu_zero := hd'.unique ((hasDerivAt_const t (0 : Plane)).congr_of_eventuallyEq hloc)
      have hm := hu_mem t ht'
      change u t ∈ circle at hm
      simp [hu_zero, circle] at hm
    have hmeasure : volume (Ioo (0 : ℝ) 1) = 0 := by
      simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
    exact ((Measure.measure_Ioo_pos volume).mpr (zero_lt_one : (0 : ℝ) < 1)).ne' hmeasure
  have hprimitive := intervalIntegral.continuousOn_primitive_interval' hu_int left_mem_uIcc
  have hx_cont : ContinuousOn x (Icc (0 : ℝ) 1) :=
    (by simpa [uIcc_of_le zero_le_one] using hprimitive :
      ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, u s) (Icc (0 : ℝ) 1)).congr htraj
  have hcost_cont : ContinuousOn (fun t => min ‖x t‖ (1 : ℝ)) (Icc (0 : ℝ) 1) :=
    (continuous_id.min continuous_const).comp_continuousOn hx_cont.norm
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (zero_lt_one : (0 : ℝ) < 1) (f := fun _ => (0 : ℝ)) continuousOn_const hcost_cont
    (fun t _ => runningCost_nonneg (x t) (u t)) (by
      obtain ⟨t, ht, ht_ne⟩ := hx_ne
      exact ⟨t, ht, lt_min (norm_pos_iff.mpr ht_ne) zero_lt_one⟩)
  simpa [cost, runningCost] using hlt

end OMA.P_mo_203109

open OMA.S_mo_203109 OMA.P_mo_203109

/-- Rotating unit controls give an unattained infimum of zero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203109.main) := by
  intro h
  have hc (x u : Plane) : |runningCost x u| ≤ 1 := by
    rw [abs_of_nonneg (runningCost_nonneg x u)]
    exact min_le_right _ _
  have hc_lsc : LowerSemicontinuous (fun p : Plane × Plane => runningCost p.1 p.2) :=
    ((continuous_norm.comp continuous_fst).min continuous_const).lowerSemicontinuous
  obtain ⟨u, x, hadm, hmin⟩ := h 2 2 1 0 0 runningCost (fun _ v => v) circle
    zero_lt_one ⟨1, hc⟩ hc_lsc contDiff_snd circle_compact
    ⟨_, _, rotating_admissible (n := 1) Nat.one_pos⟩
  let δ := cost 2 2 1 runningCost u x
  have hδ : 0 < δ := admissible_cost_pos hadm
  have hp : 0 < 2 * Real.pi := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ / (2 * Real.pi))
  have hn_pos : 0 < n := by
    exact_mod_cast (lt_of_le_of_lt (by positivity : 0 ≤ 2 / δ / (2 * Real.pi)) hn)
  have hω : 0 < (n : ℝ) * (2 * Real.pi) := by positivity
  have hlt : 2 / ((n : ℝ) * (2 * Real.pi)) < δ := by
    have hd := (div_lt_iff₀ hδ).mp ((div_lt_iff₀ hp).mp hn)
    apply (div_lt_iff₀ hω).mpr
    simpa only [mul_comm δ] using hd
  have hle : δ ≤ 2 / ((n : ℝ) * (2 * Real.pi)) :=
    (hmin _ _ (rotating_admissible hn_pos)).trans (rotating_cost_bound hω)
  exact (not_lt_of_ge hle) hlt
