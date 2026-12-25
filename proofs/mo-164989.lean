import OMAStatements.S_mo_164989

/-!
# Germs of real functions at infinity: proofs

Source: https://mathoverflow.net/questions/164989
Credit: @Kay0k1
-/

open OMA.S_mo_164989 Filter Polynomial

private lemma freq_one : ∃ᶠ x in atTop, Real.sin x = 1 := by
  rw [frequently_atTop]
  intro a
  refine ⟨Real.pi / 2 + (⌈a⌉₊ : ℝ) * (2 * Real.pi), ?_, ?_⟩
  · have h1 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
    have h2 : (0 : ℝ) ≤ (⌈a⌉₊ : ℝ) := Nat.cast_nonneg _
    have h3 := Real.pi_gt_three
    nlinarith
  · rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]

private lemma freq_neg_one : ∃ᶠ x in atTop, Real.sin x = -1 := by
  rw [frequently_atTop]
  intro a
  refine ⟨-(Real.pi / 2) + ((⌈a⌉₊ + 1 : ℕ) : ℝ) * (2 * Real.pi), ?_, ?_⟩
  · have h1 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
    have h2 : (0 : ℝ) ≤ (⌈a⌉₊ : ℝ) := Nat.cast_nonneg _
    have h3 := Real.pi_gt_three
    push_cast
    nlinarith
  · rw [Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]

private lemma poly_sign (p : Polynomial ℝ) (hp : p ≠ 0) :
    (∀ᶠ x in atTop, 0 < p.eval x) ∨ (∀ᶠ x in atTop, p.eval x < 0) := by
  by_cases hd : 0 < p.degree
  · rcases le_or_gt 0 p.leadingCoeff with hl | hl
    · left
      exact (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p hd hl).eventually_gt_atTop 0
    · right
      exact (Polynomial.tendsto_atBot_of_leadingCoeff_nonpos p hd hl.le).eventually_lt_atBot 0
  · push_neg at hd
    rw [Polynomial.eq_C_of_degree_le_zero hd] at hp ⊢
    have hc : p.coeff 0 ≠ 0 := by
      intro h
      apply hp
      rw [h, map_zero]
    rcases lt_or_gt_of_ne hc with h | h
    · right
      exact Eventually.of_forall (fun x => by simpa using h)
    · left
      exact Eventually.of_forall (fun x => by simpa using h)

private lemma ev_ne (p : Polynomial ℝ) (hp : p ≠ 0) : ∀ᶠ x in atTop, p.eval x ≠ 0 := by
  rcases poly_sign p hp with h | h
  · exact h.mono (fun x hx => hx.ne')
  · exact h.mono (fun x hx => hx.ne)

private lemma rat_total (p q r s : Polynomial ℝ) (hq : q ≠ 0) (hs : s ≠ 0) :
    EvLe (ratFun p q) (ratFun r s) ∨ EvLe (ratFun r s) (ratFun p q) := by
  set E : Polynomial ℝ := (p * s - r * q) * (q * s) with hE
  have key : ∀ᶠ x in atTop, q.eval x ≠ 0 ∧ s.eval x ≠ 0 ∧
      (ratFun p q x - ratFun r s x) * (q.eval x * s.eval x) ^ 2 = E.eval x := by
    filter_upwards [ev_ne q hq, ev_ne s hs] with x h1 h2
    refine ⟨h1, h2, ?_⟩
    simp only [ratFun, hE, eval_mul, eval_sub]
    field_simp
    try ring
  by_cases hE0 : E = 0
  · left
    filter_upwards [key] with x ⟨h1, h2, h3⟩
    rw [hE0, eval_zero] at h3
    have hpos : (q.eval x * s.eval x) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero h1 h2)
    have := (mul_eq_zero.1 h3).resolve_right hpos
    linarith
  · rcases poly_sign E hE0 with h | h
    · right
      filter_upwards [key, h] with x ⟨h1, h2, h3⟩ h4
      have hpos : 0 < (q.eval x * s.eval x) ^ 2 := by positivity
      have : 0 < ratFun p q x - ratFun r s x := by
        by_contra hc
        push_neg at hc
        nlinarith
      exact le_of_lt (by linarith)
    · left
      filter_upwards [key, h] with x ⟨h1, h2, h3⟩ h4
      have hpos : 0 < (q.eval x * s.eval x) ^ 2 := by positivity
      have : ratFun p q x - ratFun r s x < 0 := by
        by_contra hc
        push_neg at hc
        nlinarith
      exact le_of_lt (by linarith)

private lemma exp_dom (p : Polynomial ℝ) : ∀ᶠ x in atTop, p.eval x < Real.exp x := by
  have h1 : (fun x => p.eval x) =O[atTop] (fun x => (X ^ p.natDegree : Polynomial ℝ).eval x) := by
    apply Polynomial.isBigO_atTop_of_degree_le
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_le_natDegree
  have h2 : (fun x => (X ^ p.natDegree : Polynomial ℝ).eval x) = fun x => x ^ p.natDegree := by
    funext x
    simp
  rw [h2] at h1
  have h3 := (h1.trans_isLittleO (Real.isLittleO_pow_exp_atTop (n := p.natDegree))).def
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [h3] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp] at hx
  have := le_abs_self (p.eval x)
  have := Real.exp_pos x
  linarith

private lemma log_small (ε : ℝ) (hε : 0 < ε) : ∀ᶠ x in atTop, Real.log x < x ^ ε := by
  have h := (isLittleO_log_rpow_atTop hε).def (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hx
  have hp : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
  rw [abs_of_pos hp] at hx
  have := le_abs_self (Real.log x)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_164989.main := by
  refine ⟨⟨?_, ?_⟩, ?_, poly_sign, rat_total, ⟨?_, ?_⟩, exp_dom, ⟨?_, log_small⟩⟩
  · intro h
    obtain ⟨x, hx, hs⟩ := (h.and_frequently freq_one).exists
    simp only [Pi.zero_apply] at hx
    linarith
  · intro h
    obtain ⟨x, hx, hs⟩ := (h.and_frequently freq_neg_one).exists
    simp only [Pi.zero_apply] at hx
    linarith
  · refine ⟨fun x => max (Real.sin x) 0, fun x => max (-Real.sin x) 0, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨x, hx, hs⟩ := (h.and_frequently freq_one).exists
      simp only [Pi.zero_apply, hs] at hx
      norm_num at hx
    · intro h
      obtain ⟨x, hx, hs⟩ := (h.and_frequently freq_neg_one).exists
      simp only [Pi.zero_apply, hs] at hx
      norm_num at hx
    · refine Eventually.of_forall (fun x => ?_)
      simp only [Pi.mul_apply, Pi.zero_apply]
      rcases le_total (Real.sin x) 0 with h | h
      · rw [max_eq_right h, zero_mul]
      · rw [max_eq_right (by linarith : -Real.sin x ≤ 0), mul_zero]
  · intro c
    exact eventually_gt_atTop c
  · intro ε hε
    filter_upwards [eventually_gt_atTop (1 / ε), eventually_gt_atTop 0] with x hx hx0
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ hx0]
    rw [div_lt_iff₀ hε] at hx
    linarith
  · intro c
    exact Real.tendsto_log_atTop.eventually_gt_atTop c
