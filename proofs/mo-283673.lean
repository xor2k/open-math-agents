import OMAStatements.S_mo_283673
open OMA.S_mo_283673
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_283673.main := by
  intro X _ _ Λ
  constructor
  · rintro ⟨ε, hε, hballs⟩
    by_cases hs : Λ.support.Nonempty
    · obtain ⟨z, hz⟩ := hs
      let V : Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun r => Λ (Metric.ball z r)
      have hmono : Monotone V := by
        intro r s hrs
        exact measure_mono (Metric.ball_subset_ball (show (r : ℝ) ≤ s from hrs))
      have hV : ∀ r, 0 < V r ∧ V r < ∞ := by
        intro r
        have h := hballs r r.property z hz z hz
        change ε * V r < V r at h
        refine ⟨lt_of_le_of_lt bot_le h, lt_top_iff_ne_top.mpr ?_⟩
        intro ht
        rw [ht, ENNReal.mul_top hε.ne'] at h
        exact (lt_irrefl _ h)
      let δ := min ε 1
      have hδ : 0 < δ := lt_min hε zero_lt_one
      have hδle : δ ≤ 1 := min_le_right _ _
      have hδfin : δ < ∞ := lt_of_le_of_lt hδle ENNReal.one_lt_top
      have hinv : δ⁻¹ * δ = 1 := ENNReal.inv_mul_cancel hδ.ne' hδfin.ne
      refine ⟨V, hmono, hV, δ⁻¹, ?_, ENNReal.inv_lt_top.mpr hδ, ?_⟩
      · simpa using (ENNReal.inv_le_inv.mpr hδle)
      · intro r x hx
        have hδeps : δ ≤ ε := min_le_left _ _
        have h1 : δ * V r ≤ Λ (Metric.ball x r) := by
          calc
            δ * V r ≤ ε * V r := by gcongr
            _ ≤ Λ (Metric.ball x r) := (hballs r r.property x hx z hz).le
        have h2 : δ * Λ (Metric.ball x r) ≤ V r := by
          calc
            δ * Λ (Metric.ball x r) ≤ ε * Λ (Metric.ball x r) := by gcongr
            _ ≤ V r := (hballs r r.property z hz x hx).le
        refine ⟨?_, ?_⟩
        · simpa using h1
        · calc
            Λ (Metric.ball x r) = δ⁻¹ * (δ * Λ (Metric.ball x r)) := by
              rw [← mul_assoc, hinv, one_mul]
            _ ≤ δ⁻¹ * V r := by gcongr
    · refine ⟨fun _ => 1, fun _ _ _ => le_rfl, fun _ => ⟨zero_lt_one, ENNReal.one_lt_top⟩,
        1, le_rfl, ENNReal.one_lt_top, ?_⟩
      intro r x hx
      exact (hs ⟨x, hx⟩).elim
  · rintro ⟨V, _, hV, K, hK, hKfin, hballs⟩
    have hK0 : 0 < K := zero_lt_one.trans_le hK
    have ha : 0 < K⁻¹ := ENNReal.inv_pos.mpr hKfin.ne
    have hafin : K⁻¹ < ∞ := ENNReal.inv_lt_top.mpr hK0
    have hinv : K⁻¹ * K = 1 := ENNReal.inv_mul_cancel hK0.ne' hKfin.ne
    obtain ⟨c, hc, hc1⟩ := exists_between (zero_lt_one : (0 : ℝ≥0∞) < 1)
    refine ⟨c * K⁻¹ * K⁻¹, pos_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc.ne' ha.ne') ha.ne'), ?_⟩
    intro r hr x hx y hy
    let s : Set.Ioi (0 : ℝ) := ⟨r, hr⟩
    have hx' := (hballs s x hx).1
    have hy' := (hballs s y hy).2
    have hpos : 0 < K⁻¹ * V s := pos_iff_ne_zero.mpr (mul_ne_zero ha.ne' (hV s).1.ne')
    have hfin : K⁻¹ * V s < ∞ := ENNReal.mul_lt_top hafin (hV s).2
    calc
      c * K⁻¹ * K⁻¹ * Λ (Metric.ball y r) ≤ c * K⁻¹ * K⁻¹ * (K * V s) :=
        by gcongr
      _ = c * (K⁻¹ * V s) := by
        rw [mul_assoc (c * K⁻¹), ← mul_assoc K⁻¹ K, hinv, one_mul, mul_assoc]
      _ < K⁻¹ * V s := by
        conv_rhs => rw [← one_mul (K⁻¹ * V s)]
        exact ENNReal.mul_lt_mul_left hpos.ne' hfin.ne hc1
      _ ≤ Λ (Metric.ball x r) := hx'
