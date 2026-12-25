import OMAStatements.S_arxiv_2308_00494
import Mathlib

open scoped RealInnerProductSpace

namespace OMA_Helpers
open OMA.S_arxiv_2308_00494

lemma bracket_pos (v : Velocity) : 0 < bracket v := by
  unfold bracket; positivity

lemma weight_bound (v n : Velocity) (δ χ l : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1)
    (hc0 : 0 ≤ χ) (hc1 : χ ≤ 1) :
    0 < weight v n δ χ (-l) ∧
    1 ≤ Real.sqrt (1 + ‖n‖ ^ 2) * bracket v ^ l * weight v n δ χ (-l) := by
  have hB := bracket_pos v
  have hP : 0 < bracket v ^ l := Real.rpow_pos_of_pos hB l
  have hS : 1 ≤ Real.sqrt (1 + ‖n‖ ^ 2) := by
    rw [Real.one_le_sqrt]; nlinarith [sq_nonneg ‖n‖]
  unfold weight
  rw [Real.rpow_neg hB.le]
  split_ifs with h
  · refine ⟨by positivity, ?_⟩
    rw [mul_assoc, mul_inv_cancel₀ hP.ne', mul_one]
    exact hS
  · have hT : 0 < Real.sqrt (δ ^ 2 + (⟪v, n⟫ / bracket v) ^ 2 * χ) := by positivity
    refine ⟨by positivity, ?_⟩
    have hq : (⟪v, n⟫ / bracket v) ^ 2 ≤ ‖n‖ ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have hb : bracket v ^ 2 = 1 + ‖v‖ ^ 2 := by
        unfold bracket; exact Real.sq_sqrt (by positivity)
      have hi : ⟪v, n⟫ ^ 2 ≤ (‖v‖ * ‖n‖) ^ 2 :=
        sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm v n))
          (le_of_abs_le (abs_real_inner_le_norm v n))
      rw [hb]
      nlinarith [sq_nonneg ‖n‖]
    have hle : Real.sqrt (δ ^ 2 + (⟪v, n⟫ / bracket v) ^ 2 * χ) ≤
        Real.sqrt (1 + ‖n‖ ^ 2) := by
      apply Real.sqrt_le_sqrt
      have := mul_le_of_le_one_right (sq_nonneg (⟪v, n⟫ / bracket v)) hc1
      nlinarith
    have e : Real.sqrt (1 + ‖n‖ ^ 2) * bracket v ^ l *
        ((bracket v ^ l)⁻¹ / Real.sqrt (δ ^ 2 + (⟪v, n⟫ / bracket v) ^ 2 * χ)) =
        Real.sqrt (1 + ‖n‖ ^ 2) / Real.sqrt (δ ^ 2 + (⟪v, n⟫ / bracket v) ^ 2 * χ) := by
      field_simp
    rw [e, one_le_div hT]
    exact hle

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_00494.main := by
  intro v n δ χ l f K M k h0 h1 hc0 hc1 hMK hk w a b
  obtain ⟨hw, hb⟩ := OMA_Helpers.weight_bound v n δ χ l h0 h1 hc0 hc1
  change 0 < w at hw
  change 1 ≤ _ * w at hb
  have hB := OMA_Helpers.bracket_pos v
  have hD : 0 < K - M := sub_pos.2 hMK
  have hk1 : 0 < k - 1 := sub_pos.2 hk
  have ha0 : 0 ≤ a := le_max_right _ _
  have hb0 : 0 ≤ b := le_max_right _ _
  have hab : a ≤ b := max_le_max (by nlinarith) le_rfl
  have hDp : 0 < (K - M) ^ (k - 1) := Real.rpow_pos_of_pos hD _
  have hWp : 0 < w ^ (k - 1) := Real.rpow_pos_of_pos hw _
  constructor
  · rw [le_div_iff₀ (by positivity)]
    rcases le_total (f - K * w) 0 with h | h
    · have : a = 0 := max_eq_right h
      simp [this]
    · apply mul_le_mul_of_nonneg_left _ ha0
      rw [← Real.mul_rpow hD.le hw.le]
      apply Real.rpow_le_rpow (by positivity) _ hk1.le
      exact le_trans (by linarith) (le_max_left (f - M * w) 0)
  · have h2 : a * b ^ (k - 1) ≤ b ^ k := by
      have e : b ^ k = b * b ^ (k - 1) := by
        rw [← Real.rpow_one_add' hb0 (by linarith)]
        congr 1; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg hb0 _)
    have h3 : 1 ≤ Real.sqrt (1 + ‖n‖ ^ 2) ^ (k - 1) *
        OMA.S_arxiv_2308_00494.bracket v ^ (l * (k - 1)) * w ^ (k - 1) := by
      rw [Real.rpow_mul hB.le, ← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) hw.le]
      exact Real.one_le_rpow hb hk1.le
    rw [div_le_div_iff₀ (by positivity) hDp]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hb0 k)
    rw [one_mul] at h4
    have h5 := mul_le_mul_of_nonneg_right (h2.trans h4) hDp.le
    refine h5.trans (le_of_eq ?_)
    ring
