import OMAStatements.S_arxiv_2205_14416

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_14416.main := by
  intro q z w hq hz hw hdist
  let a : ℂ := (q : ℂ) + z
  let b : ℂ := (q : ℂ) + w
  have ha_re : q ≤ a.re := by
    simpa [a] using hz
  have hb_re : q ≤ b.re := by
    simpa [b] using hw
  have ha_norm : q ≤ ‖a‖ := ha_re.trans (Complex.re_le_norm a)
  have hb_norm : q ≤ ‖b‖ := hb_re.trans (Complex.re_le_norm b)
  have hre : a.re ≤ 2 * b.re := by
    have hdiff := (Complex.re_le_norm (z - w)).trans hdist
    simp only [Complex.sub_re] at hdiff
    simp only [a, b, Complex.add_re, Complex.ofReal_re]
    linarith only [hdiff, hw]
  have hnorm : ‖b‖ ≤ 2 * ‖a‖ := by
    have hdist' : ‖w - z‖ ≤ q := by
      rwa [norm_sub_rev]
    calc
      ‖b‖ = ‖a + (w - z)‖ := by
        congr 1
        dsimp [a, b]
        ring
      _ ≤ ‖a‖ + ‖w - z‖ := norm_add_le _ _
      _ ≤ 2 * ‖a‖ := by linarith
  have hsq : ‖b‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 := calc
    ‖b‖ ^ 2 ≤ (2 * ‖a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = 4 * ‖a‖ ^ 2 := by ring
  have ha_pos : 0 < ‖a‖ ^ 2 := pow_pos (hq.trans_le ha_norm) 2
  have hb_pos : 0 < ‖b‖ ^ 2 := pow_pos (hq.trans_le hb_norm) 2
  change (1 / a).re ≤ 8 * (1 / b).re
  simp only [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
  rw [← mul_div_assoc, div_le_div_iff₀ ha_pos hb_pos]
  calc
    a.re * ‖b‖ ^ 2 ≤ (2 * b.re) * (4 * ‖a‖ ^ 2) :=
      mul_le_mul hre hsq hb_pos.le (mul_nonneg (by norm_num) (hq.trans_le hb_re).le)
    _ = (8 * b.re) * ‖a‖ ^ 2 := by ring
