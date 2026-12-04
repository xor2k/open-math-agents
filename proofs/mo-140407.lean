import OMAStatements.S_mo_140407
open OMA.S_mo_140407
open MeasureTheory

lemma mo140407_linear_le (a c x : ℝ) (ha : 0 < a) :
    c * |x| ≤ (a / 4) * x ^ 2 + c ^ 2 / a := by
  have hs : (c * |x| - (a / 4) * x ^ 2) * a ≤ c ^ 2 := by
    rw [← sq_abs x]
    nlinarith only [sq_nonneg (a / 2 * |x| - c)]
  linarith [(le_div_iff₀ ha).2 hs]

theorem OMA.solution : type_of% @OMA.S_mo_140407.main := by
  intro lam η hlam hη h L u hzero hlu
  have hucont : Continuous u := hlu.continuous
  have hdcont : Continuous (density lam η u) := by
    unfold density
    fun_prop
  have hnumcont : Continuous (fun x => u x * density lam η u x) :=
    hucont.mul hdcont
  have hLip (x : ℝ) : |u x| ≤ (L : ℝ) * (|x| + |h|) := by
    have hl := hlu.dist_le_mul x h
    rw [Real.dist_eq, hzero, sub_zero, Real.dist_eq] at hl
    have ht := abs_sub_le x 0 h
    simp only [sub_zero, zero_sub, abs_neg] at ht
    exact hl.trans (mul_le_mul_of_nonneg_left ht L.coe_nonneg)
  let c : ℝ := (η + 1) * (L : ℝ)
  let K : ℝ := c * |h| + c ^ 2 / lam
  have hexp (x : ℝ) :
      Real.exp (|u x|) * density lam η u x ≤
        Real.exp K * Real.exp (-(lam / 4) * x ^ 2) := by
    unfold density
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ : -η * u x ≤ η * |u x| := by
      simpa only [neg_mul, mul_neg] using
        (mul_le_mul_of_nonneg_left (neg_le_abs (u x)) hη.le)
    have h₂ := mul_le_mul_of_nonneg_left (hLip x) (show 0 ≤ η + 1 by linarith)
    have h₃ := mo140407_linear_le lam c x hlam
    dsimp [K] at ⊢
    dsimp [c] at h₃ ⊢
    linarith only [h₁, h₂, h₃]
  have hpos (x : ℝ) : 0 < density lam η u x :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hgauss : Integrable (fun x : ℝ => Real.exp K * Real.exp (-(lam / 4) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (show 0 < lam / 4 by positivity)).const_mul _
  have hdint : Integrable (density lam η u) := by
    apply hgauss.mono' hdcont.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (hpos x)]
    calc
      density lam η u x ≤ Real.exp (|u x|) * density lam η u x := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (Real.one_le_exp (abs_nonneg (u x))) (hpos x).le
      _ ≤ _ := hexp x
  have hnint : Integrable (fun x => u x * density lam η u x) := by
    apply hgauss.mono' hnumcont.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hpos x)]
    exact (mul_le_mul_of_nonneg_right
      (show |u x| ≤ Real.exp (|u x|) by linarith [Real.add_one_le_exp (|u x|)])
      (hpos x).le).trans (hexp x)
  let A : ℝ := Real.exp (-η * L * (1 + |h|))
  let b : ℝ := lam / 2 + η * L
  have hb : 0 < b := add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have hA : 0 < A := Real.exp_pos _
  have hlower (x : ℝ) : A * Real.exp (-b * x ^ 2) ≤ density lam η u x := by
    have hx : |x| ≤ 1 + x ^ 2 := by
      rw [← sq_abs x]
      nlinarith only [sq_nonneg (|x| - 1 / 2)]
    have hu : u x ≤ (L : ℝ) * (1 + |h| + x ^ 2) :=
      (le_abs_self _).trans ((hLip x).trans
        (mul_le_mul_of_nonneg_left (by linarith) L.coe_nonneg))
    have hh := mul_le_mul_of_nonneg_left hu hη.le
    unfold A density
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [b]
    linarith only [hh]
  have hlowint : A * Real.sqrt (Real.pi / b) ≤ ∫ x, density lam η u x := by
    have hh := integral_mono ((integrable_exp_neg_mul_sq hb).const_mul A) hdint hlower
    rw [integral_const_mul, integral_gaussian] at hh
    exact hh
  have hlowpos : 0 < A * Real.sqrt (Real.pi / b) :=
    mul_pos hA (Real.sqrt_pos.2 (div_pos Real.pi_pos hb))
  have hdpos : 0 < ∫ x, density lam η u x := hlowpos.trans_le hlowint
  have hupper (x : ℝ) :
      u x * density lam η u x ≤ (1 / η) * Real.exp (-(lam / 2) * x ^ 2) := by
    have hh : η * u x ≤ Real.exp (η * u x) := by
      linarith [Real.add_one_le_exp (η * u x)]
    have hh' : u x * Real.exp (-η * u x) ≤ 1 / η := by
      apply (le_div_iff₀ hη).2
      have hk := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-η * u x)).le
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero] at hk
      rw [neg_mul]
      convert hk using 1
      ring
    simpa only [density, mul_assoc] using
      mul_le_mul_of_nonneg_right hh' (Real.exp_pos (-(lam / 2) * x ^ 2)).le
  have huppint :
      (∫ x, u x * density lam η u x) ≤ (1 / η) * Real.sqrt (Real.pi / (lam / 2)) := by
    have hh := integral_mono hnint
      ((integrable_exp_neg_mul_sq (show 0 < lam / 2 by positivity)).const_mul (1 / η)) hupper
    rw [integral_const_mul, integral_gaussian] at hh
    exact hh
  refine ⟨hdint, hnint, hdpos, ?_⟩
  have hG : 0 ≤ (1 / η) * Real.sqrt (Real.pi / (lam / 2)) := by positivity
  calc
    _ ≤ ((1 / η) * Real.sqrt (Real.pi / (lam / 2))) / (∫ x, density lam η u x) :=
      div_le_div_of_nonneg_right huppint hdpos.le
    _ ≤ ((1 / η) * Real.sqrt (Real.pi / (lam / 2))) / (A * Real.sqrt (Real.pi / b)) :=
      div_le_div_of_nonneg_left hG hlowpos hlowint
    _ = bound lam η h L := by
      unfold bound A b
      ring
