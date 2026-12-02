import OMAStatements.S_mo_269479

/-!
# A function with compact Fourier spectrum cannot vanish off the cone

Michael Renardy's argument on MathOverflow uses analyticity and the identity theorem.
The holomorphic extension uses differentiation under the integral as in `mo-206023`,
and its restriction to the real axis uses the real trace argument from `mo-483989`.
-/

open MeasureTheory
open scoped FourierTransform Topology

namespace OMA

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Bounded frequency support makes the inverse Fourier transform analytic along every line. -/
private lemma analytic_inverseFourier_line {g : Plane → ℂ}
    (hg : Integrable g) (hs : tsupport g ⊆ Metric.ball 0 1) (a v : Plane) :
    AnalyticOnNhd ℝ (fun t : ℝ => 𝓕⁻ g (a + t • v)) Set.univ := by
  let phase (ξ w : Plane) : ℂ := (↑(2 * Real.pi * inner ℝ ξ w) : ℂ) * Complex.I
  let K (w : Plane) : ℝ := (2 * Real.pi) * ‖w‖
  have hphase (ξ w : Plane) (hξ : ξ ∈ Function.support g) : ‖phase ξ w‖ ≤ K w := by
    have hξ' : ‖ξ‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hs (subset_tsupport g hξ)
    calc
      ‖phase ξ w‖ = (2 * Real.pi) * |inner ℝ ξ w| := by
        simp [phase, Complex.norm_real, Real.norm_eq_abs, Real.pi_pos.le]
      _ ≤ (2 * Real.pi) * (‖ξ‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ ≤ K w := by
        exact mul_le_mul_of_nonneg_left
          (by simpa using mul_le_mul_of_nonneg_right hξ'.le (norm_nonneg w)) (by positivity)
  let E (z : ℂ) (ξ : Plane) : ℂ := Complex.exp (phase ξ a + z * phase ξ v)
  let F (z : ℂ) (ξ : Plane) := E z ξ * g ξ
  let D (z : ℂ) (ξ : Plane) := E z ξ * phase ξ v * g ξ
  have hphaseCont (w : Plane) : Continuous (fun ξ => phase ξ w) := by
    dsimp [phase]
    fun_prop
  have hE (z : ℂ) : Continuous (E z) :=
    Complex.continuous_exp.comp ((hphaseCont a).add (continuous_const.mul (hphaseCont v)))
  have hF (z : ℂ) : AEStronglyMeasurable (F z) volume :=
    (hE z).aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hD (z : ℂ) : AEStronglyMeasurable (D z) volume :=
    ((hE z).mul (hphaseCont v)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hdiff (z : ℂ) (ξ : Plane) : HasDerivAt (fun z => F z ξ) (D z ξ) z := by
    simpa [F, D, E] using
      ((((hasDerivAt_id z).mul_const (phase ξ v)).const_add (phase ξ a)).cexp.mul_const (g ξ))
  let H (z : ℂ) : ℂ := ∫ ξ, F z ξ
  have hH : Differentiable ℂ H := by
    intro z₀
    let r := ‖z₀‖ + 1
    let M := Real.exp (K a + r * K v)
    have hr : ‖z₀‖ < r := lt_add_of_pos_right _ zero_lt_one
    have hbound (ξ : Plane) (hξ : ξ ∈ Function.support g) (z : ℂ) (hz : ‖z‖ ≤ r) :
        ‖E z ξ‖ ≤ M := by
      change ‖Complex.exp _‖ ≤ Real.exp _
      rw [Complex.norm_exp, Real.exp_le_exp]
      calc
        (phase ξ a + z * phase ξ v).re ≤ ‖phase ξ a + z * phase ξ v‖ :=
          Complex.re_le_norm _
        _ ≤ ‖phase ξ a‖ + ‖z‖ * ‖phase ξ v‖ := by
          rw [← norm_mul]
          exact norm_add_le _ _
        _ ≤ K a + r * K v := by
          gcongr <;> exact hphase _ _ hξ
    have hInt : Integrable (F z₀) := by
      refine (hg.norm.const_mul M).mono' (hF z₀) (Filter.Eventually.of_forall fun ξ => ?_)
      by_cases hξ : ξ ∈ Function.support g
      · change ‖E z₀ ξ * g ξ‖ ≤ M * ‖g ξ‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbound ξ hξ z₀ hr.le) (norm_nonneg _)
      · have hzero : g ξ = 0 := by simpa using hξ
        simp [F, hzero]
    have hNhd : Metric.ball (0 : ℂ) r ∈ 𝓝 z₀ :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hr)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D) (bound := fun ξ => (M * K v) * ‖g ξ‖)
      hNhd (.of_forall hF) hInt (hD z₀) ?_ (hg.norm.const_mul _)
      (.of_forall fun ξ z _ => hdiff z ξ)).2.differentiableAt
    filter_upwards with ξ z hz
    by_cases hξ : ξ ∈ Function.support g
    · have hz' : ‖z‖ ≤ r := (show ‖z‖ < r by
        simpa [Metric.mem_ball, dist_zero_right] using hz).le
      simp only [D, norm_mul]
      gcongr
      · exact hbound ξ hξ z hz'
      · exact hphase ξ v hξ
    · have hzero : g ξ = 0 := by simpa using hξ
      simp [D, hzero]
  have htrace : (fun t : ℝ => 𝓕⁻ g (a + t • v)) = (fun t : ℝ => H (t : ℂ)) := by
    funext t
    rw [Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards with ξ
    rw [smul_eq_mul, inner_add_right, real_inner_smul_right]
    simp only [F, E, phase, Complex.ofReal_mul, Complex.ofReal_add]
    congr 2
    ring
  rw [htrace]
  intro t _
  exact ((hH.analyticAt (t : ℂ)).restrictScalars (𝕜 := ℝ)).comp
    (Complex.ofRealCLM.analyticAt t)

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269479.main) := by
  rintro ⟨δ, hδ, f, hf, ⟨x, hx⟩, -, hzero, hs⟩
  let fC : Plane → ℂ := fun y => f y
  obtain ⟨g, hg, hgs, heq⟩ :
      ∃ g : Plane → ℂ, Integrable g ∧ tsupport g ⊆ Metric.ball 0 1 ∧ fC = 𝓕⁻ g := by
    rcases hs with ⟨hfInt, hfSupport⟩ | ⟨g, hg, hgs, heq⟩
    · have hInt : Integrable fC := Complex.ofRealCLM.integrable_comp hfInt
      -- Fourier continuity and inversion apply as in `mo-359831`.
      have hCont : Continuous (𝓕 fC) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ hInt
      have hCompact : HasCompactSupport (𝓕 fC) :=
        (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset isClosed_closure
          (hfSupport.trans Metric.ball_subset_closedBall)
      have hSpectrumInt : Integrable (𝓕 fC) := hCont.integrable_of_hasCompactSupport hCompact
      have hInv := (Complex.continuous_ofReal.comp hf.continuous).fourierInv_fourier_eq
        hInt hSpectrumInt
      exact ⟨𝓕 fC, hSpectrumInt, hfSupport, hInv.symm⟩
    · exact ⟨g, hg, hgs, funext heq⟩
  let a : Plane := EuclideanSpace.single 0 1
  let line : ℝ → Plane := fun t => a + t • (x - a)
  have ha : |inner ℝ a S_mo_269479.e1| < δ * ‖a‖ := by
    simpa [a, S_mo_269479.e1, EuclideanSpace.inner_single_right, PiLp.single_apply] using hδ
  have hLine : (fun t => 𝓕⁻ g (line t)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    have hOpen : IsOpen {t : ℝ | |inner ℝ (line t) S_mo_269479.e1| < δ * ‖line t‖} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have hNear : ∀ᶠ t : ℝ in 𝓝 0, |inner ℝ (line t) S_mo_269479.e1| < δ * ‖line t‖ :=
      hOpen.mem_nhds (by simpa [line] using ha)
    filter_upwards [hNear] with t ht
    have hPos : 0 < ‖line t‖ := by
      by_contra! h
      rw [le_antisymm h (norm_nonneg _), mul_zero] at ht
      exact (abs_nonneg _).not_gt ht
    have hft := hzero (line t) (not_lt_of_ge ((div_lt_iff₀ hPos).2 ht).le)
    rw [← heq]
    simp [fC, hft]
  have hAnalytic : AnalyticOnNhd ℝ (fun t => 𝓕⁻ g (line t)) Set.univ :=
    analytic_inverseFourier_line hg hgs a (x - a)
  have hOne := hAnalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hLine (Set.mem_univ (1 : ℝ))
  have hl : line 1 = x := by simp [line]
  apply hx
  have hxz : (f x : ℂ) = 0 := by simpa [← heq, fC, hl] using hOne
  exact Complex.ofReal_eq_zero.mp hxz
