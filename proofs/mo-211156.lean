import OMAStatements.S_mo_211156
import Mathlib

open MeasureTheory Set Filter Topology

namespace OMA_Helpers

noncomputable def g (t : ℝ) : ℝ := 1 / Real.Gamma (1 - t)

lemma g_cont : Continuous g := by
  have h1 : Continuous fun t : ℝ => (Complex.Gamma ((1 - t : ℝ) : ℂ))⁻¹ :=
    Complex.differentiable_one_div_Gamma.continuous.comp
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))
  have h2 := Complex.continuous_re.comp h1
  have : g = fun t : ℝ => (Complex.re ((Complex.Gamma ((1 - t : ℝ) : ℂ))⁻¹)) := by
    funext t
    rw [Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.ofReal_re, g, one_div]
  rw [this]; exact h2

lemma g0 : g 0 = 1 := by simp [g]

noncomputable def Fn (n : ℕ) (u : ℝ) : ℝ := (n : ℝ) ^ (-u) / Real.Gamma (-u)

lemma Fn_eq (n : ℕ) (hn : 0 < n) (u : ℝ) :
    Fn n u = -(Real.exp (-(Real.log n * u)) * (u * g u)) := by
  unfold Fn g
  have hp : (n : ℝ) ^ (-u) = Real.exp (-(Real.log n * u)) := by
    rw [Real.rpow_def_of_pos (by exact_mod_cast hn)]
    congr 1; ring
  rw [hp]
  by_cases hu : u = 0
  · subst hu; simp
  · have h := Real.Gamma_add_one (s := -u) (neg_ne_zero.mpr hu)
    have h' : Real.Gamma (1 - u) = -u * Real.Gamma (-u) := by
      rw [← h]; ring_nf
    rw [h']
    by_cases hg : Real.Gamma (-u) = 0
    · simp [hg]
    · field_simp

lemma I_eq (n : ℕ) (hn : 0 < n) :
    OMA.S_mo_211156.I n
      = ∫ u in (0:ℝ)..1, Real.exp (-(Real.log n * u)) * (u * g u) := by
  unfold OMA.S_mo_211156.I
  have h1 : (∫ x in (0:ℝ)..1, (n : ℝ) ^ (x - 1) / Real.Gamma (x - 1))
      = ∫ x in (0:ℝ)..1, Fn n (1 - x) := by
    apply intervalIntegral.integral_congr
    intro x _
    unfold Fn
    simp only [neg_sub]
  have h2 : (∫ x in (0:ℝ)..1, Fn n (1 - x)) = ∫ x in (1 - 1 : ℝ)..(1 - 0), Fn n x :=
    intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (f := Fn n) 1
  simp only [sub_self, sub_zero] at h2
  have h3 : (∫ x in (0:ℝ)..1, Fn n x)
      = ∫ x in (0:ℝ)..1, -(Real.exp (-(Real.log n * x)) * (x * g x)) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact Fn_eq n hn x
  rw [h1, h2, h3, intervalIntegral.integral_neg, neg_neg]

lemma subst_eq (L : ℝ) (hL : 0 < L) :
    L ^ 2 * ∫ u in (0:ℝ)..1, Real.exp (-(L * u)) * (u * g u)
      = ∫ s in (0:ℝ)..L, s * Real.exp (-s) * g (s / L) := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (f := fun s : ℝ => s * Real.exp (-s) * g (s / L)) (c := L) hL.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  have h1 : (∫ x in (0:ℝ)..1, (L * x) * Real.exp (-(L * x)) * g (L * x / L))
      = L * ∫ u in (0:ℝ)..1, Real.exp (-(L * u)) * (u * g u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only
    rw [mul_div_cancel_left₀ _ hL.ne']
    ring
  have h2 : L * ∫ u in (0:ℝ)..1, Real.exp (-(L * u)) * (u * g u)
      = L⁻¹ * ∫ s in (0:ℝ)..L, s * Real.exp (-s) * g (s / L) := by
    rw [← h1]; exact h
  calc L ^ 2 * ∫ u in (0:ℝ)..1, Real.exp (-(L * u)) * (u * g u)
      = L * (L * ∫ u in (0:ℝ)..1, Real.exp (-(L * u)) * (u * g u)) := by ring
    _ = L * (L⁻¹ * ∫ s in (0:ℝ)..L, s * Real.exp (-s) * g (s / L)) := by rw [h2]
    _ = _ := by field_simp

noncomputable def FF (n : ℕ) (s : ℝ) : ℝ :=
  Set.indicator (Set.Ioc 0 (Real.log n)) (fun s => s * Real.exp (-s) * g (s / Real.log n)) s

noncomputable def BB (M : ℝ) (s : ℝ) : ℝ :=
  Set.indicator (Set.Ioi 0) (fun s : ℝ => M * (s * Real.exp (-s))) s

noncomputable def FL (s : ℝ) : ℝ :=
  Set.indicator (Set.Ioi 0) (fun s : ℝ => s * Real.exp (-s)) s

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_211156.main := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖g t‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn g_cont.continuousOn
  have hM0 : 0 ≤ M := by
    have := hM 0 ⟨le_refl _, zero_le_one⟩
    rw [g0] at this
    simp at this
    linarith
  have hLt : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hint : IntegrableOn (fun s : ℝ => s * Real.exp (-s)) (Ioi 0) := by
    have := Real.GammaIntegral_convergent (show (0:ℝ) < 2 by norm_num)
    refine this.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only
    rw [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
  have hval : ∫ s in Ioi (0:ℝ), s * Real.exp (-s) = 1 := by
    have h := Real.Gamma_eq_integral (show (0:ℝ) < 2 by norm_num)
    rw [Real.Gamma_two] at h
    rw [h]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    simp only
    rw [show (2:ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm]
  have hlim : ∫ s, FL s = 1 := by
    unfold FL
    rw [integral_indicator measurableSet_Ioi]
    exact hval
  have key : Tendsto (fun n : ℕ => ∫ s, FF n s) atTop (𝓝 (∫ s, FL s)) := by
    apply tendsto_integral_of_dominated_convergence (BB M)
    · intro n
      have hc : Continuous fun s : ℝ => s * Real.exp (-s) * g (s / Real.log n) :=
        (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).mul
          (g_cont.comp (continuous_id.div_const _))
      exact (hc.measurable.indicator measurableSet_Ioc).aestronglyMeasurable
    · unfold BB
      exact (integrable_indicator_iff measurableSet_Ioi).mpr (Integrable.const_mul hint M)
    · intro n
      refine Eventually.of_forall (fun s => ?_)
      by_cases hs : s ∈ Ioc 0 (Real.log n)
      · have hs0 : 0 < s := hs.1
        have hL : 0 < Real.log n := lt_of_lt_of_le hs.1 hs.2
        unfold FF BB
        rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show s ∈ Ioi (0:ℝ) from hs0)]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hs0 (Real.exp_pos _))]
        have : |g (s / Real.log n)| ≤ M := by
          have := hM (s / Real.log n) ⟨div_nonneg hs0.le hL.le, (div_le_one hL).mpr hs.2⟩
          rwa [Real.norm_eq_abs] at this
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left this (by positivity)
      · unfold FF BB
        rw [Set.indicator_of_notMem hs, norm_zero]
        apply Set.indicator_nonneg
        intro a ha
        exact mul_nonneg hM0 (mul_nonneg (Set.mem_Ioi.mp ha).le (Real.exp_pos _).le)
    · refine Eventually.of_forall (fun s => ?_)
      by_cases hs : 0 < s
      · have hev : ∀ᶠ n : ℕ in atTop, s ≤ Real.log n := hLt.eventually_ge_atTop s
        have hg : Tendsto (fun n : ℕ => g (s / Real.log n)) atTop (𝓝 1) := by
          have h0 : Tendsto (fun n : ℕ => s / Real.log n) atTop (𝓝 0) :=
            Tendsto.div_atTop tendsto_const_nhds hLt
          have := (g_cont.tendsto 0).comp h0
          rwa [g0] at this
        have h3 := hg.const_mul (s * Real.exp (-s))
        rw [mul_one] at h3
        have h4 : FL s = s * Real.exp (-s) :=
          Set.indicator_of_mem (show s ∈ Ioi (0:ℝ) from hs) _
        rw [h4]
        refine h3.congr' ?_
        filter_upwards [hev] with n hn
        unfold FF
        exact (Set.indicator_of_mem (s := Ioc 0 (Real.log n)) ⟨hs, hn⟩
          (fun s => s * Real.exp (-s) * g (s / Real.log n))).symm
      · have h1 : ∀ n : ℕ, FF n s = 0 := fun n => Set.indicator_of_notMem (fun h => hs h.1) _
        have h2 : FL s = 0 := Set.indicator_of_notMem (fun h => hs h) _
        simp only [h1, h2]
        exact tendsto_const_nhds
  rw [hlim] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hL : 0 < Real.log n := Real.log_pos hn1
  have e1 : ∫ s, FF n s
      = ∫ s in Ioc 0 (Real.log n), s * Real.exp (-s) * g (s / Real.log n) :=
    integral_indicator measurableSet_Ioc
  rw [e1, ← intervalIntegral.integral_of_le hL.le, ← subst_eq _ hL,
    I_eq n (by omega)]
  ring
