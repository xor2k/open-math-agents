import OMAStatements.S_mo_509165

theorem OMA.solution : type_of% @OMA.S_mo_509165.main := by
  intro r h
  have hr0 : 0 < r := by
    by_contra hc; push Not at hc
    nlinarith [sq_nonneg r, mul_nonpos_iff.2 (Or.inr ⟨hc, sq_nonneg r⟩)]
  have hr9 : r < 9 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.2 hc)]
  have hr85 : 17/2 < r := by
    by_contra hc; push Not at hc
    rcases le_total r 1 with h1 | h1
    · nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg r), sq_nonneg (4*r-1)]
    · have hq : 0 ≤ r^2 - r/2 - 1/4 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.2 hc) hq]
  have hs2 : Real.sqrt (1 + 8 * r) ^ 2 = 1 + 8 * r := Real.sq_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt (1 + 8 * r) := Real.sqrt_pos.2 (by linarith)
  set s := Real.sqrt (1 + 8 * r) with hs_def
  have hs_hi : s < 9 := by nlinarith
  have harg : 0 < 74 - 8 * r + 58 / s := by
    have := div_pos (by norm_num : (0:ℝ) < 58) hs0; linarith
  have ht2 : Real.sqrt (74 - 8 * r + 58 / s) ^ 2 = 74 - 8 * r + 58 / s := Real.sq_sqrt harg.le
  have ht0 : 0 < Real.sqrt (74 - 8 * r + 58 / s) := Real.sqrt_pos.2 harg
  set t := Real.sqrt (74 - 8 * r + 58 / s) with ht_def
  have hE : s^6 - 75*s^4 + 403*s^2 - 841 = 0 := by
    have : s^6 - 75*s^4 + 403*s^2 - 841 = (s^2)^3 - 75*(s^2)^2 + 403*s^2 - 841 := by ring
    rw [this, hs2]; linear_combination 512*h
  have h58 : s * (58 / s) = 58 := by field_simp
  set p := ((5+s)^2 - t^2)/64 with hp_def
  have hp : 64 * s * p = 2*s^3+10*s^2-50*s-58 := by
    rw [hp_def, ht2]; linear_combination (-s)*hs2 - h58
  set q := -p - (25 - s^2)/16 with hq_def
  have hpq : 2*p*q = 1 := by
    have key : s^2 * (2*p*q - 1) = 0 := by
      rw [hq_def]
      linear_combination (1/512)*hE + (-2*(s*p + (2*s^3+10*s^2-50*s-58)/64)/64 - s*(25-s^2)/(8*64)) * hp
    have : s^2 ≠ 0 := by positivity
    have := (mul_eq_zero.1 key).resolve_left this
    linarith
  have hlin : (5+s)/4*q + (5-s)/4*p = -3/2 := by
    rw [hq_def]; linear_combination (-1/128)*hp
  have hfac : ∀ x : ℝ, 2 * x ^ 4 - 5 * x ^ 3 + 3 * x + 1 =
      2 * ((x - (5 + s - t)/8) * (x - (5 + s + t)/8)) * (x^2 - (5-s)/4 * x + q) := by
    intro x
    have e : (x - (5 + s - t)/8) * (x - (5 + s + t)/8) = x^2 - (5+s)/4*x + p := by
      rw [hp_def]; ring
    rw [e, hq_def]
    rw [hq_def] at hlin hpq
    linear_combination (2*x)*hlin - hpq
  have hdisc : 16 * s * (4*q - ((5-s)/4)^2) = s^3 - 75*s + 58 := by
    rw [hq_def]; linear_combination (-1)*hp
  have hpos3 : 0 < s^3 - 75*s + 58 := by
    nlinarith [mul_pos (sub_pos.2 hs_hi) (by linarith : (0:ℝ) < 74 - 8*r)]
  have hdpos : 0 < 4*q - ((5-s)/4)^2 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_iff.2 (Or.inl ⟨(by linarith : (0:ℝ) ≤ 16 * s), hc⟩)]
  refine ⟨?_, ?_⟩
  · intro heq; linarith
  · intro x
    have hQ : 0 < x^2 - (5-s)/4 * x + q := by nlinarith [sq_nonneg (2*x - (5-s)/4)]
    rw [hfac x]
    constructor
    · intro h0
      have : (x - (5 + s - t)/8) * (x - (5 + s + t)/8) = 0 := by
        rcases mul_eq_zero.1 h0 with h1 | h1
        · rcases mul_eq_zero.1 h1 with h2 | h2
          · norm_num at h2
          · exact h2
        · linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · left; linarith
      · right; linarith
    · rintro (h1 | h1) <;> rw [h1] <;> ring
