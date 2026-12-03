import OMAStatements.S_arxiv_2610_03633
import Mathlib

open scoped InnerProductSpace NNReal

private lemma norm_le_of_strong_mono {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {gy : Y → Y} {μ C : ℝ} (hμ : 0 < μ) (hC : 0 ≤ C)
    (hmono : ∀ y z, μ * ‖y - z‖ ^ 2 ≤ ⟪gy y - gy z, y - z⟫_ℝ)
    {y z : Y} (hbound : ‖gy y - gy z‖ ≤ C) :
    ‖y - z‖ ≤ C / μ := by
  have h1 : μ * ‖y - z‖ ^ 2 ≤ C * ‖y - z‖ := by
    calc μ * ‖y - z‖ ^ 2 ≤ ⟪gy y - gy z, y - z⟫_ℝ := hmono y z
      _ ≤ ‖gy y - gy z‖ * ‖y - z‖ := real_inner_le_norm _ _
      _ ≤ C * ‖y - z‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  rcases eq_or_lt_of_le (norm_nonneg (y - z)) with h0 | hpos
  · rw [← h0]
    exact div_nonneg hC hμ.le
  · rw [le_div_iff₀ hμ]
    have h2 : μ * ‖y - z‖ * ‖y - z‖ ≤ C * ‖y - z‖ := by
      linarith [sq (‖y - z‖)]
    nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_03633.main := by
  intro X Y _ _ _ _ gy gx fx μ t Cf L hμ htpos hmono hLip y₀ yt hy₀ hyt a a' ha ha'
  dsimp only
  have h1 : ‖yt a - y₀‖ ≤ t * Cf / μ := by
    have hC : 0 ≤ t * Cf := mul_nonneg htpos.le (le_trans (norm_nonneg a) ha)
    refine norm_le_of_strong_mono hμ hC hmono ?_
    have hgy : gy (yt a) - gy y₀ = -(t • a) := by
      have := hyt a
      rw [hy₀, sub_zero]
      exact eq_neg_of_add_eq_zero_left this
    rw [hgy, norm_neg, norm_smul, Real.norm_of_nonneg htpos.le]
    exact mul_le_mul_of_nonneg_left ha htpos.le
  have h2 : ‖yt a - yt a'‖ ≤ (t / μ) * ‖a - a'‖ := by
    have hC : 0 ≤ t * ‖a - a'‖ := mul_nonneg htpos.le (norm_nonneg _)
    have hle : ‖yt a - yt a'‖ ≤ t * ‖a - a'‖ / μ := by
      refine norm_le_of_strong_mono hμ hC hmono ?_
      have hgy : gy (yt a) - gy (yt a') = -(t • (a - a')) := by
        have ha1 := hyt a
        have ha2 := hyt a'
        have h1' : gy (yt a) = -(t • a) := eq_neg_of_add_eq_zero_left ha1
        have h2' : gy (yt a') = -(t • a') := eq_neg_of_add_eq_zero_left ha2
        rw [h1', h2', smul_sub]
        abel
      rw [hgy, norm_neg, norm_smul, Real.norm_of_nonneg htpos.le]
    simpa [mul_div_assoc', div_mul_eq_mul_div] using hle
  have h3 : ‖(fx + t⁻¹ • (gx (yt a) - gx y₀)) - (fx + t⁻¹ • (gx (yt a') - gx y₀))‖ ≤
      ((L : ℝ) / μ) * ‖a - a'‖ := by
    have hsub : (fx + t⁻¹ • (gx (yt a) - gx y₀)) - (fx + t⁻¹ • (gx (yt a') - gx y₀)) =
        t⁻¹ • (gx (yt a) - gx (yt a')) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le)]
    have hLip_norm : ‖gx (yt a) - gx (yt a')‖ ≤ (L : ℝ) * ‖yt a - yt a'‖ := by
      simpa [dist_eq_norm] using hLip.dist_le_mul (yt a) (yt a')
    calc t⁻¹ * ‖gx (yt a) - gx (yt a')‖
        ≤ t⁻¹ * ((L : ℝ) * ‖yt a - yt a'‖) :=
          mul_le_mul_of_nonneg_left hLip_norm (inv_nonneg.mpr htpos.le)
      _ ≤ t⁻¹ * ((L : ℝ) * ((t / μ) * ‖a - a'‖)) := by
          gcongr
      _ = ((L : ℝ) / μ) * ‖a - a'‖ := by
          have htne : t ≠ 0 := htpos.ne'
          field_simp [htne]
  exact ⟨h1, h2, h3⟩
