import OMAStatements.S_mo_345245
import Mathlib

open Complex Set Metric Filter MeasureTheory Asymptotics
open scoped Topology

namespace OMA.Mo345245

open OMA.S_mo_345245

private noncomputable def fractionalPart : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator (fun x ↦ (↑(Int.fract x : ℝ) : ℂ))

private lemma norm_fractionalPart (x : ℝ) : ‖fractionalPart x‖ ≤ 1 := by
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · simpa [fractionalPart, hx, abs_of_nonneg (Int.fract_nonneg x)] using (Int.fract_lt_one x).le
  · simp [fractionalPart, hx]

private lemma differentiableAt_mellin_fractionalPart {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin fractionalPart) (-s) := by
  apply mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := (-s).re - 1)
  · apply LocallyIntegrable.locallyIntegrableOn
    apply (locallyIntegrable_const (1 : ℝ)).mono
    · exact (measurable_id.fract.complex_ofReal.indicator measurableSet_Ioi).aestronglyMeasurable
    · exact Eventually.of_forall fun x ↦ by simpa using norm_fractionalPart x
  · refine isBigO_of_le atTop fun x ↦ ?_
    simpa using norm_fractionalPart x
  · simpa
  · refine isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp [fractionalPart, not_lt_of_ge hx.2.le]
  · linarith

private noncomputable def regularZeta (s : ℂ) : ℂ :=
  s - (s - 1) * s * mellin fractionalPart (-s)

private lemma differentiableAt_regularZeta {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ regularZeta s := by
  have h := (differentiableAt_mellin_fractionalPart hs).comp s
    (differentiableAt_id.neg : DifferentiableAt ℂ (fun z : ℂ ↦ -z) s)
  unfold regularZeta
  exact differentiableAt_id.sub (((differentiableAt_id.sub_const 1).mul differentiableAt_id).mul h)

private lemma mellin_fractionalPart_eq (s : ℂ) :
    mellin fractionalPart (-s) =
      ∫ x in Ioi (1 : ℝ), (↑(Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
  rw [mellin, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : 1 < x
  · simp [fractionalPart, hx, zero_lt_one.trans hx, mul_comm, smul_eq_mul]
  · simp [fractionalPart, hx]

private lemma integrable_fractionalPart {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (↑(Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) (Ioi 1) := by
  have h : -s.re - 1 < -1 := by linarith
  apply (integrableOn_Ioi_rpow_of_lt h zero_lt_one).mono'
  · exact ((measurable_id.fract.complex_ofReal).mul (measurable_id.complex_ofReal.pow_const _)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx' : 0 < x := zero_lt_one.trans hx
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx', sub_re, neg_re, one_re,
      norm_real, Real.norm_of_nonneg (Int.fract_nonneg x)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hx'.le _) (Int.fract_lt_one x).le

private lemma norm_mellin_fractionalPart {s : ℂ} (hs : 0 < s.re) :
    ‖mellin fractionalPart (-s)‖ ≤ 1 / s.re := by
  rw [mellin_fractionalPart_eq]
  have h : -s.re - 1 < -1 := by linarith
  calc
    _ ≤ ∫ x in Ioi (1 : ℝ), ‖(↑(Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioi (1 : ℝ), x ^ (-s.re - 1) := by
      apply setIntegral_mono_on (integrable_fractionalPart hs).norm
        (integrableOn_Ioi_rpow_of_lt h zero_lt_one) measurableSet_Ioi
      intro x hx
      have hx' : 0 < x := zero_lt_one.trans hx
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx', sub_re, neg_re, one_re,
        norm_real, Real.norm_of_nonneg (Int.fract_nonneg x)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hx'.le _) (Int.fract_lt_one x).le
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt h zero_lt_one, Real.one_rpow]
      ring_nf

/-- Abel summation separates the integral of the floor function into the pole term
and the Mellin transform of the fractional part. -/
private lemma floor_integral_eq {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s * ((s - 1)⁻¹ - mellin fractionalPart (-s)) := by
  rw [← LSeries_one_eq_riemannZeta hs,
    LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hs (LSeriesSummable_one_iff.mpr hs) (by
      apply isBigO_of_le atTop
      intro n
      simp),
    mellin_fractionalPart_eq]
  congr 1
  have h : (-s).re < -1 := by simpa
  have hi := integrableOn_Ioi_cpow_of_lt h zero_lt_one
  have hf : (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s)) = (s - 1)⁻¹ := by
    rw [integral_Ioi_cpow_of_lt h zero_lt_one, ofReal_one, one_cpow,
      show -s + 1 = -(s - 1) by ring]
    rw [neg_div_neg_eq, one_div]
  rw [← hf, ← integral_sub hi (integrable_fractionalPart (by linarith))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
  simp only [Pi.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel,
    neg_add']
  rw [cpow_sub _ _ hx', cpow_one]
  rw [Int.fract, ofReal_sub, ← natCast_floor_eq_intCast_floor (zero_lt_one.trans hx).le, ofReal_natCast]
  field_simp
  ring

/-- The same formula extends the product `(s - 1) * ζ(s)` across the pole. -/
private lemma regularZeta_eq {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    regularZeta s = (s - 1) * riemannZeta s := by
  let U : Set ℂ := {z | 0 < z.re}
  let g : ℂ → ℂ := Function.update (fun z ↦ (z - 1) * riemannZeta z) 1 1
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUconv : Convex ℝ U := convex_halfSpace_gt reLm.isLinear 0
  have hg : DifferentiableOn ℂ g U := by
    refine (differentiableOn_compl_singleton_and_continuousAt_iff (hU.mem_nhds (show (1 : ℂ) ∈ U by simp [U]))).mp ?_
    constructor
    · change DifferentiableOn ℂ (Function.update (fun z ↦ (z - 1) * riemannZeta z) 1 1) _
      refine DifferentiableOn.congr (f := fun z ↦ (z - 1) * riemannZeta z) ?_ ?_
      · intro z hz
        exact ((differentiableAt_id.sub_const 1).mul
          (differentiableAt_riemannZeta hz.2)).differentiableWithinAt
      · intro z hz
        exact Function.update_of_ne hz.2 ..
    · rw [continuousAt_iff_punctured_nhds, show g 1 = 1 by simp [g]]
      apply riemannZeta_residue_one.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hne : z ≠ 1 := hz
      simp [g, hne]
  have hreg : DifferentiableOn ℂ regularZeta U :=
    fun z hz ↦ (differentiableAt_regularZeta hz).differentiableWithinAt
  have heq : regularZeta =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    change 1 < z.re at hz
    have hz' : z ≠ 1 := by intro e; simp [e] at hz
    dsimp [g]
    rw [Function.update_of_ne hz', floor_integral_eq hz, regularZeta]
    field_simp
  simpa [g, Function.update_of_ne hne] using
    (hreg.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      (hg.analyticOnNhd hU) hUconv.isPreconnected (show (2 : ℂ) ∈ U by norm_num [U]) heq hs

private lemma zeta_growth {s : ℂ} (hs : 1 / 2 ≤ s.re) (hi : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 3 * ‖s‖ := by
  have hd : 1 ≤ ‖s - 1‖ := hi.trans (by simpa using abs_im_le_norm (s - 1))
  have hne : s - 1 ≠ 0 := by intro h; rw [h, norm_zero] at hd; norm_num at hd
  have h := regularZeta_eq (by linarith : 0 < s.re) (sub_ne_zero.mp hne)
  have heq : riemannZeta s = s * ((s - 1)⁻¹ - mellin fractionalPart (-s)) := by
    apply (mul_left_cancel₀ hne)
    rw [← h, regularZeta]
    field_simp
  rw [heq, norm_mul, mul_comm 3]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hI := norm_mellin_fractionalPart (by linarith : 0 < s.re)
  have h₂ : 1 / s.re ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h₁ : ‖(s - 1)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hd
  linarith [norm_sub_le ((s - 1)⁻¹) (mellin fractionalPart (-s))]

private lemma zeta_sub_one_bound {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ 3 / 4 := by
  have tail (z : ℂ) (hz : 1 < z.re) :
      HasSum (fun n : ℕ ↦ 1 / (n + 1 + 1 : ℂ) ^ z) (riemannZeta z - 1) := by
    have h₀ : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ z) :=
      Complex.summable_one_div_nat_cpow.mpr hz
    have h₁ := (summable_nat_add_iff 1).2 h₀
    have h₂ : Summable (fun n : ℕ ↦ 1 / (n + 1 : ℂ) ^ z) := by simpa using h₁
    have hs' := h₂.tsum_eq_zero_add
    rw [← zeta_eq_tsum_one_div_nat_add_one_cpow hz] at hs'
    have hh := ((summable_nat_add_iff 1).2 h₂).hasSum
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, one_cpow, div_one] at hs' hh
    have e : (∑' (n : ℕ), 1 / (n + 1 + 1 : ℂ) ^ z) = riemannZeta z - 1 :=
      eq_sub_of_add_eq' hs'.symm
    exact e ▸ hh
  have H := tail 2 (by norm_num)
  have Hreal : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1 + 1) ^ (2 : ℝ))
      (Real.pi ^ 2 / 6 - 1) := by
    have h := Complex.reCLM.hasSum H
    convert h using 1
    · ext n
      change _ = (1 / (n + 1 + 1 : ℂ) ^ (2 : ℂ)).re
      have hp : (0 : ℝ) ≤ (n : ℝ) + 1 + 1 := by positivity
      rw [← ofReal_natCast, ← ofReal_one, ← ofReal_add, ← ofReal_add,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow hp, ← ofReal_div, ofReal_re]
    · change _ = (riemannZeta 2 - 1).re
      rw [riemannZeta_two]
      norm_cast
  have hnorm := (tail s (by linarith)).norm_le_of_bounded Hreal (fun n ↦ by
    rw [norm_div, norm_one, ← ofReal_natCast, ← ofReal_one, ← ofReal_add, ← ofReal_add,
      norm_cpow_eq_rpow_re_of_pos (by positivity)]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) n])
  have hpi := Real.pi_lt_d2
  have hp := Real.pi_pos
  nlinarith [mul_pos (sub_pos.mpr hpi) (show 0 < 3.15 + Real.pi by positivity)]

private lemma right_log {s : ℂ} (hs : 2 ≤ s.re) :
    riemannZeta s ∈ slitPlane ∧ ‖Complex.log (riemannZeta s)‖ ≤ 3 := by
  have h := zeta_sub_one_bound hs
  have hx : ‖riemannZeta s - 1‖ < 1 := by linarith
  constructor
  · have hh := abs_re_le_norm (riemannZeta s - 1)
    rw [sub_re, one_re] at hh
    exact Or.inl (by linarith [neg_le_abs ((riemannZeta s).re - 1)])
  · calc
      _ ≤ ‖riemannZeta s - 1‖ ^ 2 * (1 - ‖riemannZeta s - 1‖)⁻¹ / 2 +
            ‖riemannZeta s - 1‖ := by
        simpa using norm_log_one_add_le hx
      _ ≤ (3 / 4 : ℝ) ^ 2 * (1 - 3 / 4)⁻¹ / 2 + 3 / 4 := by gcongr
      _ ≤ 3 := by norm_num

/-- A primitive of the logarithmic derivative, normalized at the disk center,
exponentiates to the original function. -/
private lemma disk_log {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : ∀ z ∈ ball 0 R, DifferentiableAt ℂ g z) (hn : ∀ z ∈ ball 0 R, g z ≠ 0) :
    ∃ f : ℂ → ℂ, f 0 = Complex.log (g 0) ∧
      (∀ z ∈ ball 0 R, HasDerivAt f (deriv g z / g z) z) ∧
      ∀ z ∈ ball 0 R, Complex.exp (f z) = g z := by
  have hd : DifferentiableOn ℂ g (ball 0 R) := fun z hz ↦ (hg z hz).differentiableWithinAt
  have hd' := (hd.deriv isOpen_ball).div hd hn
  obtain ⟨f, hf0, hf⟩ := hd'.isExactOn_ball.with_val_at 0 (Complex.log (g 0))
  refine ⟨f, hf0, hf, ?_⟩
  let k := fun z ↦ Complex.exp (f z) / g z
  have hk : ∀ z ∈ ball 0 R, HasDerivAt k 0 z := by
    intro z hz
    have hh := (hf z hz).cexp.div (hg z hz).hasDerivAt (hn z hz)
    change HasDerivAt k _ z at hh
    simp only [Pi.div_apply] at hh
    convert hh using 1
    all_goals first | rfl | (field_simp [hn z hz]; ring)
  have h0 := mem_ball_self (x := (0 : ℂ)) hR
  intro z hz
  have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
    (fun z hz ↦ (hk z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hk z hz).deriv) hz h0
  have h1 : k 0 = 1 := by simp [k, hf0, exp_log (hn 0 h0), hn 0 h0]
  exact (div_eq_one_iff_eq (hn z hz)).mp (H.trans h1)

private lemma disk_log_eq {g f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : ∀ z ∈ ball 0 r, DifferentiableAt ℂ g z)
    (hs : ∀ z ∈ ball 0 r, g z ∈ slitPlane)
    (hf : ∀ z ∈ ball 0 r, HasDerivAt f (deriv g z / g z) z)
    (h0 : f 0 = Complex.log (g 0)) :
    EqOn f (fun z ↦ Complex.log (g z)) (ball 0 r) := by
  have hl (z) (hz : z ∈ ball 0 r) :
      HasDerivAt (fun z ↦ Complex.log (g z)) (deriv g z / g z) z := by
    exact (hg z hz).hasDerivAt.clog (hs z hz)
  exact isOpen_ball.eqOn_of_deriv_eq (convex_ball (0 : ℂ) r).isPreconnected
    (fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hl z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hf z hz).deriv.trans (hl z hz).deriv.symm) (mem_ball_self hr) h0

private noncomputable def interpolationExponent : ℝ :=
  (Real.log (9 / 4) - Real.log (1 / 2)) / (Real.log (12 / 5) - Real.log (1 / 2))

open HadamardThreeLines in
/-- The exponential map turns the annulus into a vertical strip for interpolation. -/
private lemma disk_interpolation {f : ℂ → ℂ} {M : ℝ}
    (hM : 3 ≤ M) (hf : DifferentiableOn ℂ f (ball 0 (49 / 20)))
    (hsmall : ∀ z, ‖z‖ ≤ 1 / 2 → ‖f z‖ ≤ 3) (hlarge : ∀ z, ‖z‖ ≤ 12 / 5 → ‖f z‖ ≤ M)
    {z : ℂ} (hz₁ : 1 / 2 ≤ ‖z‖) (hz₂ : ‖z‖ ≤ 9 / 4) :
    ‖f z‖ ≤ 3 * M ^ interpolationExponent := by
  let l := Real.log (1 / 2)
  let u := Real.log (12 / 5)
  have hlu : l < u := Real.log_lt_log (by norm_num) (by norm_num)
  let F : ℂ → ℂ := f ∘ Complex.exp
  have hclosed : IsClosed (verticalClosedStrip l u) :=
    isClosed_Icc.preimage continuous_re
  have hsub : closure (verticalStrip l u) ⊆ verticalClosedStrip l u :=
    closure_minimal (fun y hy ↦ ⟨hy.1.le, hy.2.le⟩) hclosed
  have hmaps : ∀ y ∈ verticalClosedStrip l u, ‖Complex.exp y‖ ≤ 12 / 5 := by
    intro y hy
    rw [norm_exp, ← Real.exp_log (by norm_num : (0 : ℝ) < 12 / 5)]
    exact Real.exp_le_exp.mpr hy.2
  have hFd : DiffContOnCl ℂ F (verticalStrip l u) := by
    apply DifferentiableOn.diffContOnCl
    apply hf.comp differentiable_exp.differentiableOn
    intro y hy
    rw [mem_ball_zero_iff]
    exact (hmaps y (hsub hy)).trans_lt (by norm_num)
  have hFb : BddAbove ((norm ∘ F) '' verticalClosedStrip l u) := by
    refine ⟨M, ?_⟩
    rintro v ⟨y, hy, rfl⟩
    exact hlarge _ (hmaps y hy)
  have hFa : ∀ y ∈ re ⁻¹' {l}, ‖F y‖ ≤ 3 := by
    intro y hy
    have e : y.re = l := hy
    apply hsmall
    rw [norm_exp, e, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
  have hFm : ∀ y ∈ re ⁻¹' {u}, ‖F y‖ ≤ M := by
    intro y hy
    have e : y.re = u := hy
    exact hlarge _ (hmaps y ⟨hlu.le.trans_eq e.symm, e.le⟩)
  have hz0 : 0 < ‖z‖ := by linarith
  have hzlog : Complex.log z ∈ verticalClosedStrip l u := by
    change l ≤ (Complex.log z).re ∧ (Complex.log z).re ≤ u
    rw [log_re]
    exact ⟨Real.log_le_log (by norm_num) hz₁, Real.log_le_log hz0 (hz₂.trans (by norm_num))⟩
  have H := norm_le_interp_of_mem_verticalClosedStrip' hlu hzlog hFd hFb hFa hFm
  change ‖f (Complex.exp (Complex.log z))‖ ≤ _ at H
  rw [exp_log (norm_pos_iff.mp hz0), log_re] at H
  refine H.trans (mul_le_mul ?_ ?_ (Real.rpow_nonneg (by linarith) _) (by norm_num))
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) ?_ |>.trans_eq
      (Real.rpow_one 3)
    have hnonneg : 0 ≤ (Real.log ‖z‖ - l) / (u - l) :=
      div_nonneg (sub_nonneg.mpr (Real.log_le_log (by norm_num) hz₁)) (sub_nonneg.mpr hlu.le)
    linarith
  · apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.log_le_log hz0 hz₂) _) (sub_nonneg.mpr hlu.le)

private lemma zero_free_at {T : ℝ} (hRH : RiemannHypothesisUpTo (T + 100)) {s : ℂ}
    (hs : 1 / 2 < s.re) (hi : |s.im| ≤ T + 100) : riemannZeta s ≠ 0 := by
  by_cases h : s.re < 1
  · intro hzero
    have hcrit := hRH s hzero (by linarith) h hi
    linarith
  · exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt h)

private noncomputable def zetaLogBound (t : ℝ) : ℝ :=
  3 * (400 * (1 + 3 * Real.log (|t| + 3))) ^ interpolationExponent

/-- Borel–Carathéodory gives a logarithmic bound on the larger circle, and
interpolation with the Dirichlet-series bound on the smaller circle reduces its exponent. -/
private lemma local_log_bound {T t : ℝ} (ht : |t| ≤ T)
    (hRH : RiemannHypothesisUpTo (T + 100)) (ht' : 4 ≤ |t|)
    {σ : ℝ} (hσ : σ = 3 / 4 ∨ σ = 1) :
    ‖inverseZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp (zetaLogBound t) := by
  let c : ℂ := 3 + (t : ℂ) * I
  let g : ℂ → ℂ := fun z ↦ riemannZeta (c + z)
  have hre (z : ℂ) : (c + z).re = 3 + z.re := by simp [c, mul_re]
  have him (z : ℂ) : (c + z).im = t + z.im := by simp [c, mul_im]
  have hnormc : ‖c‖ ≤ 3 + |t| := by
    simpa [c, norm_mul, norm_real] using norm_add_le (3 : ℂ) ((t : ℂ) * I)
  have hre' (z : ℂ) (hz : z ∈ ball 0 (49 / 20)) : 1 / 2 < (c + z).re := by
    rw [hre]
    linarith [mem_ball_zero_iff.mp hz, abs_re_le_norm z, neg_le_abs z.re]
  have him₁ (z : ℂ) (hz : z ∈ ball 0 (49 / 20)) : 1 ≤ |(c + z).im| := by
    rw [him]
    have hh := abs_add_le (t + z.im) (-z.im)
    rw [add_neg_cancel_right, abs_neg] at hh
    linarith [mem_ball_zero_iff.mp hz, abs_im_le_norm z]
  have him₂ (z : ℂ) (hz : z ∈ ball 0 (49 / 20)) : |(c + z).im| ≤ T + 100 := by
    rw [him]
    linarith [mem_ball_zero_iff.mp hz, abs_im_le_norm z, abs_add_le t z.im]
  have hpole (z : ℂ) (hz : z ∈ ball 0 (49 / 20)) : c + z ≠ 1 := by
    intro e
    have h := him₁ z hz
    rw [e, one_im, abs_zero] at h
    norm_num at h
  have hg (z : ℂ) (hz : z ∈ ball 0 (49 / 20)) : DifferentiableAt ℂ g z :=
    (differentiableAt_riemannZeta (hpole z hz)).comp z (differentiableAt_id.const_add c)
  obtain ⟨f, hf0, hf, he⟩ := disk_log (by norm_num) hg
    (fun z hz ↦ zero_free_at hRH (hre' z hz) (him₂ z hz))
  have hfd : DifferentiableOn ℂ f (ball 0 (49 / 20)) :=
    fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt
  have hrsub : ball (0 : ℂ) 1 ⊆ ball 0 (49 / 20) := ball_subset_ball (by norm_num)
  have hright (z : ℂ) (hz : z ∈ ball 0 1) : g z ∈ slitPlane ∧ ‖Complex.log (g z)‖ ≤ 3 := by
    apply right_log
    rw [hre]
    linarith [mem_ball_zero_iff.mp hz, abs_re_le_norm z, neg_le_abs z.re]
  have hfeq := disk_log_eq (by norm_num : (0 : ℝ) < 1)
    (fun z hz ↦ hg z (hrsub hz)) (fun z hz ↦ (hright z hz).1)
    (fun z hz ↦ hf z (hrsub hz)) hf0
  have hsmall (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) : ‖f z‖ ≤ 3 := by
    have hz' : z ∈ ball 0 1 := mem_ball_zero_iff.mpr (hz.trans_lt (by norm_num))
    rw [hfeq hz']
    exact (hright z hz').2
  let x := |t| + 3
  have hx : 3 ≤ x := by dsimp [x]; linarith [abs_nonneg t]
  have hx0 : 0 < x := by linarith
  let B := 1 + 3 * Real.log x
  have hB : 1 ≤ B := by dsimp [B]; linarith [Real.log_nonneg (show 1 ≤ x by linarith)]
  have hfre : MapsTo f (ball 0 (49 / 20)) {z | z.re ≤ B} := by
    intro z hz
    change (f z).re ≤ B
    have hgz : ‖g z‖ ≤ x ^ 3 := by
      have hcz : ‖c + z‖ ≤ 2 * x := by
        linarith [norm_add_le c z, mem_ball_zero_iff.mp hz, hnormc]
      have hzz := zeta_growth (hre' z hz).le (him₁ z hz)
      change ‖g z‖ ≤ 3 * ‖c + z‖ at hzz
      nlinarith [mul_nonneg (show 0 ≤ x from hx0.le) (show 0 ≤ x ^ 2 - 9 by nlinarith)]
    rw [← he z hz, norm_exp] at hgz
    have h := Real.log_le_log (Real.exp_pos (f z).re) hgz
    rw [Real.log_exp, Real.log_pow] at h
    norm_num at h
    linarith
  have hlarge (z : ℂ) (hz : ‖z‖ ≤ 12 / 5) : ‖f z‖ ≤ 400 * B := by
    have hz' : z ∈ ball 0 (49 / 20) := mem_ball_zero_iff.mpr (hz.trans_lt (by norm_num))
    have h0 := hsmall 0 (by simp)
    calc
      _ ≤ 2 * B * ‖z‖ / (49 / 20 - ‖z‖) +
          ‖f 0‖ * (49 / 20 + ‖z‖) / (49 / 20 - ‖z‖) :=
        borelCaratheodory (by linarith) hfd hfre (by norm_num) hz'
      _ ≤ 2 * B * (12 / 5) / (1 / 20) + 3 * (49 / 20 + 12 / 5) / (1 / 20) := by
        have hb : (0 : ℝ) ≤ B := by linarith
        gcongr <;> linarith
      _ ≤ _ := by linarith
  let z : ℂ := ((σ - 3 : ℝ) : ℂ)
  have hz₁ : 1 / 2 ≤ ‖z‖ := by rcases hσ with h | h <;> norm_num [z, h, norm_real]
  have hz₂ : ‖z‖ ≤ 9 / 4 := by rcases hσ with h | h <;> norm_num [z, h, norm_real]
  have hz' : z ∈ ball 0 (49 / 20) := mem_ball_zero_iff.mpr (hz₂.trans_lt (by norm_num))
  have hcz : c + z = (σ : ℂ) + (t : ℂ) * I := by simp [c, z]; ring
  rw [← hcz, inverseZeta, if_neg (hpole z hz')]
  change ‖(g z)⁻¹‖ ≤ _
  rw [← he z hz', ← Complex.exp_neg, norm_exp]
  apply Real.exp_le_exp.mpr
  have H := disk_interpolation (show 3 ≤ 400 * B by linarith) hfd hsmall hlarge hz₁ hz₂
  exact (le_abs_self (-(f z).re)).trans
    (by simpa only [abs_neg, zetaLogBound, B, x] using (abs_re_le_norm (f z)).trans H)

/-- The height margin excludes zeros even at limit points of the admissible heights. -/
private lemma bounded_heights (R σ : ℝ) (hσ : σ = 3 / 4 ∨ σ = 1) :
    ∃ C : ℝ, ∀ T t : ℝ, |t| ≤ T → RiemannHypothesisUpTo (T + 100) → |t| ≤ R →
      ‖inverseZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C := by
  let S : Set ℝ := {t | |t| ≤ R ∧ RiemannHypothesisUpTo (|t| + 100)}
  let w : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * I
  have hw : Continuous w := by unfold w; fun_prop
  have hre (t : ℝ) : (w t).re = σ := by simp [w, mul_re]
  have him (t : ℝ) : (w t).im = t := by simp [w, mul_im]
  have hσ' : 1 / 2 < σ := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hK : IsCompact (closure S) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal
      (fun t ht ↦ abs_le.mp ht.1) isClosed_Icc)
  have he (t : ℝ) (ht : t ∈ closure S) :
      inverseZeta (w t) = (w t - 1) / regularZeta (w t) ∧ regularZeta (w t) ≠ 0 := by
    by_cases h : w t = 1
    · simp [h, inverseZeta, regularZeta]
    have hr : 0 < (w t).re := by rw [hre]; linarith
    have hr' : 1 / 2 < (w t).re := by rwa [hre]
    obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.mp ht 1 zero_lt_one
    have htu : |t| ≤ |u| + 100 := by
      rw [Real.dist_eq] at hd
      linarith [abs_sub_abs_le_abs_sub t u]
    have hn := zero_free_at hu.2 hr' (by rwa [him])
    rw [inverseZeta, if_neg h, regularZeta_eq hr h]
    exact ⟨by rw [div_mul_cancel_left₀ (sub_ne_zero.mpr h)],
      mul_ne_zero (sub_ne_zero.mpr h) hn⟩
  have hc : ContinuousOn (fun t ↦ inverseZeta (w t)) (closure S) := by
    intro t ht
    have hr : 0 < (w t).re := by rw [hre]; linarith
    have hc' : ContinuousAt (fun u ↦ regularZeta (w u)) t :=
      (differentiableAt_regularZeta hr).continuousAt.comp hw.continuousAt
    apply ContinuousWithinAt.congr (((hw.continuousAt.sub continuousAt_const).div hc'
      (he t ht).2).continuousWithinAt)
    · exact fun u hu ↦ (he u hu).1
    · exact (he t ht).1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨C, fun T t ht hRH htR ↦ hC t (subset_closure ?_)⟩
  exact ⟨htR, fun ρ hρ hp hl hi ↦ hRH ρ hρ hp hl (hi.trans (by linarith))⟩

private lemma eventually_power_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 4 ≤ R ∧ ∀ t : ℝ, R ≤ |t| →
      Real.exp (zetaLogBound t) ≤
        (|t| + 3) ^ ε := by
  let θ := interpolationExponent
  have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 9 / 4)
  have hu := Real.log_lt_log (by norm_num : (0 : ℝ) < 9 / 4)
    (by norm_num : (9 / 4 : ℝ) < 12 / 5)
  have hθ : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ' : θ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let A := 3 * (1600 : ℝ) ^ θ
  have H := (tendsto_rpow_neg_atTop (show 0 < 1 - θ by linarith)).const_mul A
  rw [mul_zero] at H
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((tendsto_order.mp H).2 ε hε)
  refine ⟨max 4 (Real.exp (max L 1)), le_max_left .., ?_⟩
  intro t ht
  let x := |t| + 3
  have hx : 0 < x := by dsimp [x]; positivity
  let u := Real.log x
  have hxu : max L 1 ≤ u := by
    have hh : Real.exp (max L 1) ≤ x := by
      have hh' := (le_max_right (4 : ℝ) (Real.exp (max L 1))).trans ht
      dsimp [x]; linarith
    rw [← Real.log_exp (max L 1)]
    exact Real.log_le_log (Real.exp_pos _) hh
  have hu₁ : 1 ≤ u := (le_max_right L 1).trans hxu
  have hu₀ : 0 < u := by linarith
  have hL' := hL u ((le_max_left L 1).trans hxu)
  change Real.exp (3 * (400 * (1 + 3 * u)) ^ θ) ≤ x ^ ε
  rw [Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ 3 * (1600 * u) ^ θ := by
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ hθ.le) (by norm_num)
      · linarith
      · linarith
    _ = A * u ^ θ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1600) hu₀.le]
      exact (mul_assoc _ _ _).symm
    _ = (A * u ^ (-(1 - θ))) * u := by
      have h := Real.rpow_add_one hu₀.ne' (-(1 - θ))
      rw [show -(1 - θ) + 1 = θ by ring] at h
      exact (congrArg (A * ·) h).trans (mul_assoc A _ _).symm
    _ ≤ u * ε := by
      rw [mul_comm u ε]
      exact mul_le_mul_of_nonneg_right hL'.le hu₀.le

end OMA.Mo345245

open OMA.S_mo_345245 OMA.Mo345245 in
theorem OMA.solution : type_of% @OMA.S_mo_345245.main := by
  intro ε hε
  obtain ⟨R, hR, hbig⟩ := eventually_power_bound hε
  obtain ⟨C₀, hC₀⟩ := bounded_heights R (3 / 4) (Or.inl rfl)
  obtain ⟨C₁, hC₁⟩ := bounded_heights R 1 (Or.inr rfl)
  let C := max 1 (max C₀ C₁)
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨C, by linarith, ?_⟩
  intro T _ hRH σ t hσ ht
  by_cases h : R ≤ |t|
  · exact ((local_log_bound ht hRH (hR.trans h) hσ).trans (hbig t h)).trans
      (le_mul_of_one_le_left (by positivity) hC)
  · have hsmall : ‖inverseZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C := by
      rcases hσ with rfl | rfl
      · exact (hC₀ T t ht hRH (le_of_not_ge h)).trans ((le_max_left ..).trans (le_max_right ..))
      · exact (hC₁ T t ht hRH (le_of_not_ge h)).trans ((le_max_right ..).trans (le_max_right ..))
    exact hsmall.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow
      (by linarith [abs_nonneg t]) hε.le))
