import OMAStatements.S_mo_281036

open OMA.S_mo_281036

lemma oma281036_exp_int (a : ℝ) (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * |(n : ℝ)|)) := by
  have h : Summable (fun n : ℕ => Real.exp (-a) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  have hnat : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ))) := by
    simpa only [Real.exp_nat_mul, mul_comm (-a)] using h
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa using hnat

lemma oma281036_bound (s : ℂ) (hs : 0 < s.re) (k : ℤ × ℤ) :
    ‖term s k‖ ≤ (2 / s.re) *
      (Real.exp (-(s.re / 4) * |(k.1 : ℝ)|) *
        Real.exp (-(s.re / 4) * |(k.2 : ℝ)|)) := by
  have hr : 0 ≤ absK k := Real.sqrt_nonneg _
  have hrsq : absK k ^ 2 = (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsq₁ : |(k.1 : ℝ)| ^ 2 = (k.1 : ℝ) ^ 2 := sq_abs _
  have hsq₂ : |(k.2 : ℝ)| ^ 2 = (k.2 : ℝ) ^ 2 := sq_abs _
  have h₁ : |(k.1 : ℝ)| ≤ absK k := by
    nlinarith [abs_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
  have h₂ : |(k.2 : ℝ)| ≤ absK k := by
    nlinarith [abs_nonneg (k.2 : ℝ), sq_nonneg (k.1 : ℝ)]
  have hg : absK k / (g k : ℝ) ≤ absK k := by
    by_cases hz : g k = 0
    · simpa [hz] using hr
    · apply div_le_self hr
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
  have he : absK k ≤ (2 / s.re) * Real.exp (s.re * absK k / 2) := by
    have hh := Real.add_one_le_exp (s.re * absK k / 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    linarith
  have ha : Real.exp (-(s.re * absK k / 2)) ≤
      Real.exp (-(s.re / 4) * |(k.1 : ℝ)|) *
        Real.exp (-(s.re / 4) * |(k.2 : ℝ)|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h₁),
      mul_nonneg hs.le (sub_nonneg.mpr h₂)]
  have hcancel : s.re * absK k / 2 + -s.re * absK k = -(s.re * absK k / 2) := by ring
  unfold term
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc
    _ ≤ absK k * Real.exp (-s.re * absK k) :=
      mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
    _ ≤ ((2 / s.re) * Real.exp (s.re * absK k / 2)) * Real.exp (-s.re * absK k) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = (2 / s.re) * Real.exp (-(s.re * absK k / 2)) := by
      rw [mul_assoc, ← Real.exp_add, hcancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_281036.main := by
  intro s hs
  have he := oma281036_exp_int (s.re / 4) (by positivity)
  have hp : Summable (fun k : ℤ × ℤ =>
      Real.exp (-(s.re / 4) * |(k.1 : ℝ)|) *
        Real.exp (-(s.re / 4) * |(k.2 : ℝ)|)) := by
    first
    | exact he.prod_mul he
    | exact Summable.prod_mul he he
    | exact he.mul_of_nonneg he (fun _ => by positivity) (fun _ => by positivity)
    | exact Summable.mul_of_nonneg (fun _ => by positivity) (fun _ => by positivity) he he
    | exact he.prod he
    | exact Summable.prod he he
    | exact he.mul_prod_of_nonneg he (fun _ => by positivity) (fun _ => by positivity)
    | apply (summable_prod_of_nonneg (fun _ => by positivity)).mpr
      constructor
      · intro i
        exact he.mul_left _
      · simpa only [tsum_mul_left] using he.mul_right (∑' n : ℤ, Real.exp (-(s.re / 4) * |(n : ℝ)|))
  have hb := (hp.mul_left (2 / s.re)).subtype (fun k : ℤ × ℤ => k ≠ 0)
  exact Summable.of_norm_bounded hb (fun k => oma281036_bound s hs k.1)
