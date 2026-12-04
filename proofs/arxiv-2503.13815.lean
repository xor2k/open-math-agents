import OMAStatements.S_arxiv_2503_13815

open OMA.S_arxiv_2503_13815

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13815.main := by
  intro a τ x y z w v p₂₃ p₂₄ p₂₅ p₂₆ p₃₄ p₃₅ p₃₆ p₄₅ p₄₆ p₅₆ ha hτ h₁ htrace
  have hsqrt : (39 : ℝ) / 2 < Real.sqrt 390 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 390 by norm_num)
    have hn := Real.sqrt_nonneg 390
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ (39 : ℝ) / 2 + Real.sqrt 390 by linarith)
    nlinarith
  have ha' : (19 : ℝ) / 20 ≤ a := by linarith
  have hτ' : (19 : ℝ) / 20 ≤ τ := by linarith
  have hk : (9 : ℝ) / 10 ≤ a * τ := by
    have hp := mul_le_mul ha' hτ' (by norm_num) (show 0 ≤ a by linarith)
    linarith
  have hx : y + z + w + v = -x := by linarith
  have hy : z + w + v = -(x + y) := by linarith
  have hsq : (z + w + v) ^ 2 = (x + y) ^ 2 := by rw [hy, neg_sq]
  have hdiag : 0 ≤ (9 / 10 : ℝ) * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 + v ^ 2)
      - x ^ 2 - x * y - y ^ 2 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (z - w), sq_nonneg (z - v),
      sq_nonneg (w - v)]
  have hk' : 0 ≤ a * τ - 9 / 10 := sub_nonneg.mpr hk
  have ht' : 0 ≤ 1 - τ := by linarith
  have hp₁ : 0 ≤ 2 * (a * τ) - τ := by linarith
  have hp₂ : 0 ≤ 2 * (a * τ) - 1 := by linarith
  have hp₃ : 0 ≤ 2 * (a * τ) := by linarith
  calc
    b₁ a τ x y z w v p₂₃ p₂₄ p₂₅ p₂₆ p₃₄ p₃₅ p₃₆ p₄₅ p₄₆ p₅₆ =
        ((9 / 10 : ℝ) * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 + v ^ 2)
          - x ^ 2 - x * y - y ^ 2) +
        (a * τ - 9 / 10) * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 + v ^ 2) +
        (1 - τ) * x ^ 2 +
        (2 * (a * τ) - τ) * (p₂₃ ^ 2 + p₂₄ ^ 2 + p₂₅ ^ 2 + p₂₆ ^ 2) +
        (2 * (a * τ) - 1) * (p₃₄ ^ 2 + p₃₅ ^ 2 + p₃₆ ^ 2) +
        2 * (a * τ) * (p₄₅ ^ 2 + p₄₆ ^ 2 + p₅₆ ^ 2) := by
      unfold b₁
      rw [hx, hy]
      ring
    _ ≥ 0 := by positivity
