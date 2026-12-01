import OMAStatements.S_mo_239889

open MeasureTheory OMA.S_mo_239889
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_239889.main := by
  intro P _ hstart ε hε T hT g h f D Q d hd
  have hcommute (a b : ℝ) (hab : dist a b < ε) :
      (∫⁻ w, commute ε a b w ∂P a) = 0 := by
    calc
      _ = ∫⁻ _ : PathR, (0 : ℝ≥0∞) ∂P a := by
        apply lintegral_congr_ae
        filter_upwards [hstart a] with w hw
        have hball : w 0 ∈ Metric.ball b ε := by
          simpa only [Metric.mem_ball, hw] using hab
        have hzero : (0 : ℝ≥0∞) ∈
            {u | ∃ (s t : ℝ≥0), s ≤ t ∧ w s ∈ Metric.ball b ε ∧ w t = a ∧
              u = (t : ℝ≥0∞)} :=
          ⟨0, 0, le_rfl, hball, hw, by simp⟩
        exact le_antisymm (sInf_le hzero) bot_le
      _ = 0 := lintegral_zero
  have hhit (a b : ℝ) (hab : dist a b < ε) : P a (hit ε b T) = 1 := by
    calc
      P a (hit ε b T) = P a Set.univ := by
        apply measure_congr
        filter_upwards [hstart a] with w hw
        have hmem : w ∈ hit ε b T :=
          ⟨0, hT, by simpa only [Metric.mem_ball, hw] using hab⟩
        change (w ∈ hit ε b T) = (w ∈ Set.univ)
        simp [hmem]
      _ = 1 := measure_univ
  have hnear (a b : ℝ) (hab : dist a b < ε) : d a b = d a a := by
    have haa : dist a a < ε := by simpa only [dist_self] using hε
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl
    · simp only [D, hcommute a b hab, hcommute a a haa]
    · simp only [Q, hhit a b hab, hhit a a haa]
  constructor
  · intro hsep
    have hhalf : 0 < ε / 2 := half_pos hε
    have hdist : dist (0 : ℝ) (ε / 2) = ε / 2 := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hhalf]
    have hnear' : dist (0 : ℝ) (ε / 2) < ε := hdist.trans_lt (half_lt_self hε)
    have hdiag : d 0 0 = 0 := (hsep 0 0).2 rfl
    have hzero : d 0 (ε / 2) = 0 := (hnear 0 (ε / 2) hnear').trans hdiag
    exact (ne_of_gt hhalf) ((hsep 0 (ε / 2)).1 hzero).symm
  · intro hdiag a b _ hab
    exact (hnear a b hab).trans (hdiag a)
