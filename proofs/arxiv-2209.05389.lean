import OMAStatements.S_arxiv_2209_05389
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_05389.main := by
  intro N s q lam A B C D hN hs0 hs1 hq_low hq_high hA hB hC hD h1 h2
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hq_pos : 0 < q := by
    have : 0 < 4 * s / N := by positivity
    linarith
  have hden_pos : 0 < 2 * N - (N - 2 * s) * q := by linarith
  have hnum_pos : 0 < (q - 2) * N - 4 * s := by
    have : (2 + 4 * s / N) * N < q * N := mul_lt_mul_of_pos_right hq_low hN_pos
    have hdiv : (2 + 4 * s / N) * N = 2 * N + 4 * s := by
      field_simp
    linarith
  have hk_pos : 0 < OMA.S_arxiv_2209_05389.kexp N s q := by
    unfold OMA.S_arxiv_2209_05389.kexp
    exact div_pos hnum_pos hden_pos
  have hc1 : s * A = B + (q - 2) / (2 * q) * N * D := by
    have hq0 : q ≠ 0 := hq_pos.ne'
    have h2' : (N - 2 * s) * A + (N + 2) * B = N * (A + B - D) + 2 * N / q * D := by
      have hlam : lam * C = A + B - D := by linarith
      rw [← hlam]
      linarith [h2]
    field_simp at h2' ⊢
    linarith
  have hc2 : 2 * (1 + s) * B - 2 * s * lam * C = (2 * N / q - (N - 2 * s)) * D := by
    have hq0 : q ≠ 0 := hq_pos.ne'
    have hc1' : s * (lam * C + D - B) = B + (q - 2) / (2 * q) * N * D := by
      have : A = lam * C + D - B := by linarith
      rw [← this]
      exact hc1
    field_simp at hc1' ⊢
    linarith
  have hc4 : OMA.S_arxiv_2209_05389.Φ lam q A B C D =
      (1 + s) / (2 * s) * (1 + OMA.S_arxiv_2209_05389.kexp N s q) * B -
        (1 + OMA.S_arxiv_2209_05389.kexp N s q) * lam / 2 * C := by
    unfold OMA.S_arxiv_2209_05389.Φ OMA.S_arxiv_2209_05389.kexp
    have hs0' : s ≠ 0 := hs0.ne'
    have hq0 : q ≠ 0 := hq_pos.ne'
    have hden0 : 2 * N - (N - 2 * s) * q ≠ 0 := hden_pos.ne'
    have hPhi : 1 / 2 * (A + B - lam * C) - 1 / q * D = (q - 2) / (2 * q) * D := by
      rw [h1]
      field_simp
      ring
    rw [hPhi]
    have hBC : 2 * (1 + s) * B - 2 * s * lam * C = (2 * N / q - (N - 2 * s)) * D := hc2
    have hB_expr : (1 + s) / (2 * s) * (1 + ((q - 2) * N - 4 * s) / (2 * N - (N - 2 * s) * q)) * B -
        (1 + ((q - 2) * N - 4 * s) / (2 * N - (N - 2 * s) * q)) * lam / 2 * C =
        (1 + ((q - 2) * N - 4 * s) / (2 * N - (N - 2 * s) * q)) / (4 * s) *
          (2 * (1 + s) * B - 2 * s * lam * C) := by
      field_simp
      ring
    have hk1 : 1 + ((q - 2) * N - 4 * s) / (2 * N - (N - 2 * s) * q) =
        2 * s * (q - 2) / (2 * N - (N - 2 * s) * q) := by
      rw [one_add_div hden0]
      ring
    have hden0' : 2 * (N : ℝ) - q * (N - 2 * s) ≠ 0 := by
      rw [mul_comm q]
      exact hden0
    rw [hB_expr, hBC, hk1]
    field_simp
    ring
  have hc5 : - (1 + OMA.S_arxiv_2209_05389.kexp N s q) * lam / 2 * C ≤
      OMA.S_arxiv_2209_05389.Φ lam q A B C D := by
    rw [hc4]
    have hnonneg : 0 ≤ (1 + s) / (2 * s) * (1 + OMA.S_arxiv_2209_05389.kexp N s q) * B := by
      positivity
    linarith
  exact ⟨hc1, hc2, hk_pos, hc4, hc5⟩
