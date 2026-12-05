import OMAStatements.S_mo_394192

open OMA.S_mo_394192
open InnerProductSpace

private noncomputable def radialValue (z : ℂ) : ℝ := ‖z‖ ^ 2

private noncomputable def radialEquation (z : ℂ) : ℝ :=
  (radialValue z - 1) * (radialValue z - 4)

private lemma radialValue_analytic : AnalyticOnNhd ℝ radialValue Set.univ := by
  intro z hz
  have hre : AnalyticAt ℝ (fun w : ℂ => w.re) z := Complex.reCLM.analyticAt z
  have him : AnalyticAt ℝ (fun w : ℂ => w.im) z := Complex.imCLM.analyticAt z
  change AnalyticAt ℝ (fun w : ℂ => ‖w‖ ^ 2) z
  simp only [Complex.sq_norm, Complex.normSq_apply]
  exact (hre.mul hre).add (him.mul him)

private lemma radialEquation_analytic : AnalyticOnNhd ℝ radialEquation Set.univ := by
  intro z hz
  exact ((radialValue_analytic z hz).sub analyticAt_const).mul
    ((radialValue_analytic z hz).sub analyticAt_const)

private lemma radialEquation_zero (z : ℂ) :
    radialEquation z = 0 ↔ ‖z‖ = 1 ∨ ‖z‖ = 2 := by
  change (‖z‖ ^ 2 - 1) * (‖z‖ ^ 2 - 4) = 0 ↔ _
  rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have h (r : ℝ) (hr : 0 ≤ r) : ‖z‖ ^ 2 = r ^ 2 ↔ ‖z‖ = r := by
    constructor
    · intro he
      have hh : (‖z‖ - r) * (‖z‖ + r) = 0 := by nlinarith
      rcases mul_eq_zero.mp hh with hm | hp
      · linarith
      · linarith [norm_nonneg z]
    · rintro rfl
      rfl
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  rw [show (1 : ℝ) ^ 2 = 1 by norm_num] at h1
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
  exact or_congr h1 h2

private lemma radialEquation_compact : IsCompact (radialEquation ⁻¹' {0}) := by
  have h : radialEquation ⁻¹' {0} =
      Metric.sphere (0 : ℂ) 1 ∪ Metric.sphere (0 : ℂ) 2 := by
    ext z
    simpa only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
      Metric.mem_sphere, dist_zero_right] using radialEquation_zero z
  rw [h]
  exact (isCompact_sphere _ _).union (isCompact_sphere _ _)

private lemma radialEquation_regular (z : ℂ) (hz : radialEquation z = 0) :
    fderiv ℝ radialEquation z ≠ 0 := by
  intro hzero
  have hpath : HasDerivAt (fun t : ℝ => t • z) z 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
  have hg :=
    (radialEquation_analytic ((1 : ℝ) • z) (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have hzero' : HasDerivAt (fun t : ℝ => radialEquation (t • z)) 0 1 := by
    simpa [Function.comp_def, hzero] using
      hg.comp_hasDerivAt (1 : ℝ) hpath
  have heq : (fun t : ℝ => radialEquation (t • z)) =
      fun t => (t ^ 2 * ‖z‖ ^ 2 - 1) * (t ^ 2 * ‖z‖ ^ 2 - 4) := by
    funext t
    simp [radialEquation, radialValue, mul_pow, Real.norm_eq_abs]
  have hp := ((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (‖z‖ ^ 2)
  have hh := (hp.sub_const 1).mul (hp.sub_const 4)
  have hc := hh.unique (heq ▸ hzero')
  have hz' := (radialEquation_zero z).mp hz
  rcases hz' with hz' | hz' <;> norm_num [hz'] at hc

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394192.main) := by
  intro h
  obtain ⟨u, hu, he⟩ := h radialEquation radialEquation_analytic radialEquation_regular
    radialEquation_compact radialValue radialValue_analytic
  have havg (r : ℝ) (hr : 0 ≤ r) (hz : r = 1 ∨ r = 2) : u 0 = r ^ 2 := by
    have hc : Set.EqOn u (fun _ => r ^ 2) (Metric.sphere (0 : ℂ) |r|) := by
      intro z hz'
      have hn : ‖z‖ = r := by
        simpa only [Metric.mem_sphere, dist_zero_right, abs_of_nonneg hr] using hz'
      have hg := (radialEquation_zero z).mpr (hn ▸ hz)
      simpa only [radialValue, hn] using he (show z ∈ radialEquation ⁻¹' {0} from hg)
    calc
      u 0 = Real.circleAverage u 0 r :=
        (InnerProductSpace.HarmonicOnNhd.circleAverage_eq fun x hx => hu x (Set.mem_univ x)).symm
      _ = r ^ 2 := Real.circleAverage_const_on_circle hc
  have h1 := havg 1 (by norm_num) (Or.inl rfl)
  have h2 := havg 2 (by norm_num) (Or.inr rfl)
  linarith
