import OMAStatements.S_mo_336907
import Mathlib

open OMA.S_mo_336907

theorem OMA.solution : type_of% @OMA.S_mo_336907.main := by
  intro Ω inst μ s l tr n p hl htr hn h4 hμ
  have h_cancel : tr / n * n = tr := by
    have : n ≠ 0 := ne_of_gt hn
    field_simp
  have h_eq : (4 * (tr / n) - l) * n = 4 * (tr / n * n) - n * l := by ring
  have h_prod : (4 * (tr / n) - l) * n ≤ 0 := by linarith
  have h_div4 : 4 * (tr / n) ≤ l := by
    by_contra h_lt
    have h_pos : 0 < 4 * (tr / n) - l := by linarith
    linarith [mul_pos h_pos hn]
  have h_l4 : 4 * (l / 4) = l := by ring
  have h_div : tr / n ≤ l / 4 := by linarith
  have h_sq_l : (Real.sqrt l) ^ 2 = l := Real.sq_sqrt (le_of_lt hl)
  have h_half_sq : (Real.sqrt l / 2) ^ 2 = l / 4 := by
    have : (Real.sqrt l / 2) ^ 2 = (Real.sqrt l) ^ 2 / 4 := by ring
    rw [this, h_sq_l]
  have h_le_sq : tr / n ≤ (Real.sqrt l / 2) ^ 2 := by linarith
  have h_sqrt1 : Real.sqrt (tr / n) ≤ Real.sqrt ((Real.sqrt l / 2) ^ 2) :=
    Real.sqrt_le_sqrt h_le_sq
  have h_sqrt_nonneg : 0 ≤ Real.sqrt l := Real.sqrt_nonneg l
  have h_half_nonneg : 0 ≤ Real.sqrt l / 2 := by
    have : 2 * (Real.sqrt l / 2) = Real.sqrt l := by ring
    linarith
  have h_sqrt2 : Real.sqrt ((Real.sqrt l / 2) ^ 2) = Real.sqrt l / 2 :=
    Real.sqrt_sq h_half_nonneg
  have h_sqrt : Real.sqrt (tr / n) ≤ Real.sqrt l / 2 := by linarith
  have h1 : ∀ ω, Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) ≤ s ω → l / 16 ≤ (s ω) ^ 2 := by
    intro ω hω
    have h_three_quarters : Real.sqrt l * (1 - 1 / 4) = 3 * (Real.sqrt l / 4) := by ring
    have h_half_quarters : Real.sqrt l / 2 = 2 * (Real.sqrt l / 4) := by ring
    have h_quarter : Real.sqrt l / 4 ≤ s ω := by linarith
    have h_q4 : 4 * (Real.sqrt l / 4) = Real.sqrt l := by ring
    have h_q_nonneg : 0 ≤ Real.sqrt l / 4 := by linarith
    have h_diff_nonneg : 0 ≤ s ω - Real.sqrt l / 4 := by linarith
    have h_sum_nonneg : 0 ≤ s ω + Real.sqrt l / 4 := by linarith
    have h_prod_nonneg : 0 ≤ (s ω - Real.sqrt l / 4) * (s ω + Real.sqrt l / 4) :=
      mul_nonneg h_diff_nonneg h_sum_nonneg
    have h_sq_diff : (s ω - Real.sqrt l / 4) * (s ω + Real.sqrt l / 4) =
        (s ω) ^ 2 - (Real.sqrt l / 4) ^ 2 := by ring
    have h_q_sq : (Real.sqrt l / 4) ^ 2 = l / 16 := by
      have : (Real.sqrt l / 4) ^ 2 = (Real.sqrt l) ^ 2 / 16 := by ring
      rw [this, h_sq_l]
    linarith
  refine ⟨h1, ?_⟩
  have h_sub : {ω | (s ω) ^ 2 < l / 16} ⊆
      {ω | s ω ≤ Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n)} := by
    intro ω hω
    change (s ω) ^ 2 < l / 16 at hω
    change s ω ≤ Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n)
    by_contra h_not
    have h_le : Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n) ≤ s ω := by linarith
    have h_sq_ge : l / 16 ≤ (s ω) ^ 2 := h1 ω h_le
    linarith
  have h_meas_le : μ {ω | (s ω) ^ 2 < l / 16} ≤
      μ {ω | s ω ≤ Real.sqrt l * (1 - 1 / 4) - Real.sqrt (tr / n)} :=
    MeasureTheory.measure_mono h_sub
  exact le_trans h_meas_le hμ
