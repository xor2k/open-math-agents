import OMAStatements.S_mo_172825
open OMA.S_mo_172825
open Set Filter Asymptotics

lemma mo172825_monotone {F : ℝ → ℝ} {a : ℝ}
    (h : ∀ x > a, ∃ d, 0 ≤ d ∧ HasDerivAt F d x) : MonotoneOn F (Ioi a) := by
  have hd (x) (hx : x ∈ Ioi a) : DifferentiableAt ℝ F x := by
    obtain ⟨d, _, hh⟩ := h x hx
    exact hh.differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Ioi a)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun x hx => (hd x hx).differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    obtain ⟨d, hd, hh⟩ := h x hx
    rwa [hh.deriv]

lemma mo172825_linear (k r : ℝ) : HasDerivAt (fun x : ℝ => k * x) k r := by
  simpa using (hasDerivAt_id r).const_mul k

theorem OMA.solution : type_of% @OMA.S_mo_172825.main := by
  intro ε δ hε _
  rintro ⟨u, w, C, R, hu, hw, hne, h₁, h₂, hO, _⟩
  let L : ℝ → ℝ := fun r => -Real.log (u r)
  let f : ℝ → ℝ := fun r => -(deriv u r / u r)
  let g : ℝ → ℝ := fun r => f r + deriv w r
  let df : ℝ → ℝ := fun r => f r ^ 2 - deriv (deriv u) r / u r
  let dg : ℝ → ℝ := fun r => df r + deriv (deriv w) r
  have hL (r) (hr : R < r) : HasDerivAt L (f r) r := by
    have hh := ((Real.hasDerivAt_log (hne r hr)).comp r (hu r hr).1.hasDerivAt).neg
    apply hh.congr_deriv
    simp [f, div_eq_mul_inv, mul_comm]
  have hf (r) (hr : R < r) : HasDerivAt f (df r) r := by
    have hh := (((hu r hr).2.hasDerivAt).div (hu r hr).1.hasDerivAt (hne r hr)).neg
    apply hh.congr_deriv
    dsimp [df, f]
    field_simp [hne r hr]
    ring
  have hg (r) (hr : R < r) : HasDerivAt g (dg r) r :=
    (hf r hr).add (hw r hr).2.hasDerivAt
  have hfg (r) (hr : R < r) : f r * g r - C ≤ df r := by
    have hh := h₂ r hr
    rw [neg_div] at hh
    dsimp [df, g, f]
    nlinarith only [hh]
  have hgg (r) (hr : R < r) : f r ^ 2 - C ≤ dg r := by
    have hh := h₁ r hr
    rw [neg_div] at hh
    dsimp [dg, df]
    linarith
  obtain ⟨K, hK, hbound⟩ := hO.exists_pos
  have hquadratic : ∀ᶠ r : ℝ in atTop, r ^ 2 - Real.log K ≤ L r := by
    filter_upwards [hbound.bound, eventually_ge_atTop (1 : ℝ), eventually_gt_atTop R]
      with r hr h1r hRr
    have hexp : Real.exp (-(r ^ (2 + ε))) ≤ Real.exp (-(r ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have hh := Real.rpow_le_rpow_of_exponent_le h1r (show (2 : ℝ) ≤ 2 + ε by linarith)
      rw [Real.rpow_two] at hh
      linarith
    have habs : |u r| ≤ Real.exp (Real.log K - r ^ 2) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hK]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hr
      exact hr.trans (mul_le_mul_of_nonneg_left hexp hK.le)
    have hlog := (Real.log_le_iff_le_exp (abs_pos.mpr (hne r hRr))).2 habs
    rw [Real.log_abs] at hlog
    dsimp [L]
    linarith
  have hlinear (k : ℝ) : ∀ᶠ r : ℝ in atTop, k * r ≤ L r := by
    filter_upwards [hquadratic, eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (k + |Real.log K|)] with r hr h1r hkr
    have hnon := mul_nonneg (show 0 ≤ r - k - |Real.log K| by linarith) (show 0 ≤ r by linarith)
    have hnon' := mul_nonneg (abs_nonneg (Real.log K)) (show 0 ≤ r - 1 by linarith)
    linarith only [hr, le_abs_self (Real.log K), hnon, hnon']
  let A : ℝ := |C| + 2
  have hAC : C ≤ A - 2 := by dsimp [A]; linarith [le_abs_self C]
  have hA : 2 ≤ A := by dsimp [A]; linarith [abs_nonneg C]
  let M : ℝ → ℝ := fun r => g r - 2 * L r + (1 + C) * r
  have hM : MonotoneOn M (Ioi R) := by
    apply mo172825_monotone
    intro r hr
    refine ⟨dg r - 2 * f r + (1 + C), ?_, ?_⟩
    · nlinarith only [hgg r hr, sq_nonneg (f r - 1)]
    · exact ((hg r hr).sub ((hL r hr).const_mul 2)).add (mo172825_linear (1 + C) r)
  have hgEventually : ∀ᶠ r : ℝ in atTop, A ≤ g r := by
    let a := R + 1
    have ha : R < a := by dsimp [a]; linarith
    filter_upwards [hlinear A, eventually_ge_atTop a, eventually_ge_atTop (0 : ℝ),
      eventually_ge_atTop (A - M a)] with r hLA har hr0 hAr
    have hmr := hM (show a ∈ Ioi R from ha) (show r ∈ Ioi R from ha.trans_le har) har
    have hmul := mul_nonneg (show 0 ≤ 2 * A - (1 + C) - 1 by linarith) hr0
    dsimp [M] at hmr
    change A - (g a - 2 * L a + (1 + C) * a) ≤ r at hAr
    linarith only [hmr, hmul, hLA, hAr]
  obtain ⟨b, hb⟩ := eventually_atTop.1 hgEventually
  let B := max R b
  have hBR : R ≤ B := le_max_left _ _
  have hgA (r) (hr : B < r) : A ≤ g r := hb r ((le_max_right R b).trans hr.le)
  obtain ⟨c, hc, hfc⟩ : ∃ c : ℝ, B < c ∧ A < f c := by
    by_contra! h
    let F : ℝ → ℝ := fun r => A * r - L r
    have hF : MonotoneOn F (Ioi B) := by
      apply mo172825_monotone
      intro r hr
      exact ⟨A - f r, sub_nonneg.mpr (h r hr),
        (mo172825_linear A r).sub (hL r (hBR.trans_lt hr))⟩
    let a := B + 1
    have ha : B < a := by dsimp [a]; linarith
    obtain ⟨r, hr, hLr⟩ := ((eventually_gt_atTop (max a (-F a))).and (hlinear (A + 1))).exists
    have har : a < r := (le_max_left a (-F a)).trans_lt hr
    have hrF : -F a < r := (le_max_right a (-F a)).trans_lt hr
    have hFa := hF (show a ∈ Ioi B from ha) (show r ∈ Ioi B from ha.trans har) har.le
    change F a ≤ A * r - L r at hFa
    linarith only [hFa, hrF, hLr]
  let E : ℝ → ℝ := fun r => Real.exp (-(L r + w r))
  let P : ℝ → ℝ := fun r => E r * (f r - A)
  have hE (r) : 0 < E r := Real.exp_pos _
  have hP : MonotoneOn P (Ioi B) := by
    apply mo172825_monotone
    intro r hr
    have hrR := hBR.trans_lt hr
    have hEd : HasDerivAt E (E r * (-g r)) r :=
      (((hL r hrR).add (hw r hrR).1.hasDerivAt).neg).exp
    have hPd := hEd.mul ((hf r hrR).sub_const A)
    refine ⟨E r * (df r - g r * (f r - A)), ?_, ?_⟩
    · apply mul_nonneg (hE r).le
      have hmul := mul_le_mul_of_nonneg_left (hgA r hr) (show 0 ≤ A by linarith)
      have hmul' := mul_le_mul_of_nonneg_left hA (show 0 ≤ A by linarith)
      nlinarith only [hfg r hrR, hmul, hmul', hAC, hA]
    · apply hPd.congr_deriv
      ring
  have hfA (r) (hr : c ≤ r) : A < f r := by
    have hp : 0 < P c := mul_pos (hE c) (sub_pos.mpr hfc)
    have hpr : 0 < P r := hp.trans_le
      (hP (show c ∈ Ioi B from hc) (show r ∈ Ioi B from hc.trans_le hr) hr)
    exact sub_pos.mp (pos_of_mul_pos_right hpr (hE r).le)
  let Q : ℝ → ℝ := fun r => -((f r)⁻¹ + (g r)⁻¹ + (1 / 2 : ℝ) * r)
  have hQ : MonotoneOn Q (Ioi c) := by
    apply mo172825_monotone
    intro r hr
    have hrB := hc.trans hr
    have hrR := hBR.trans_lt hrB
    have hfr := (hfA r hr.le).le
    have hgr := hgA r hrB
    have hfp : 0 < f r := by linarith
    have hgp : 0 < g r := by linarith
    have hdf := hfg r hrR
    have hdg := hgg r hrR
    have hfg₂ : 2 * C ≤ f r * g r := by
      have hh := mul_le_mul (show 2 ≤ f r by linarith) hgr (show 0 ≤ A by linarith) hfp.le
      linarith
    have hff₂ : 2 * C ≤ f r ^ 2 := by
      have hh := mul_le_mul (show 2 ≤ f r by linarith) hfr (show 0 ≤ A by linarith) hfp.le
      nlinarith only [hh, hAC]
    have hdf₀ : 0 ≤ df r := by
      have hh := mul_pos hfp hgp
      linarith
    have hdg₀ : 0 ≤ dg r := by
      nlinarith only [hdg, hff₂, sq_nonneg (f r)]
    refine ⟨-(-df r / f r ^ 2 + -dg r / g r ^ 2 + 1 / 2), ?_, ?_⟩
    · have hdfdiv : 0 ≤ df r / f r ^ 2 := div_nonneg hdf₀ (sq_nonneg _)
      have hdgdiv : 0 ≤ dg r / g r ^ 2 := div_nonneg hdg₀ (sq_nonneg _)
      rcases le_total (f r) (g r) with hle | hle
      · have hm := mul_le_mul_of_nonneg_left hle hfp.le
        have hhalf : (1 / 2 : ℝ) ≤ df r / f r ^ 2 := by
          apply (le_div_iff₀ (pow_pos hfp 2)).2
          nlinarith only [hm, hdf, hfg₂]
        rw [neg_div, neg_div]
        linarith
      · have hm := mul_le_mul hle hle hgp.le hfp.le
        have hhalf : (1 / 2 : ℝ) ≤ dg r / g r ^ 2 := by
          apply (le_div_iff₀ (pow_pos hgp 2)).2
          nlinarith only [hm, hdg, hff₂]
        rw [neg_div, neg_div]
        linarith
    · exact ((((hf r hrR).inv hfp.ne').add ((hg r hrR).inv hgp.ne')).add
        (mo172825_linear (1 / 2) r)).neg
  let a := c + 1
  let r := max a (-2 * Q a) + 1
  have ha : c < a := by dsimp [a]; linarith
  have har : a < r := by dsimp [r]; linarith [le_max_left a (-2 * Q a)]
  have hrQ : -2 * Q a < r := by dsimp [r]; linarith [le_max_right a (-2 * Q a)]
  have hQr := hQ (show a ∈ Ioi c from ha) (show r ∈ Ioi c from ha.trans har) har.le
  have hfr : 0 < f r := by linarith [hfA r (ha.trans har).le]
  have hgr : 0 < g r := by linarith [hgA r (hc.trans (ha.trans har))]
  change Q a ≤ -((f r)⁻¹ + (g r)⁻¹ + (1 / 2 : ℝ) * r) at hQr
  linarith only [hQr, hrQ, inv_nonneg.mpr hfr.le, inv_nonneg.mpr hgr.le]
