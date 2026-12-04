import OMAStatements.S_mo_308040

open OMA.S_mo_308040
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_308040.main := by
  intro n T hT μ hfin hμ p C hC hm hb
  let x : RoundSphere n :=
    ⟨EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), by
      simp [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_single]⟩
  have bound : ∀ t ∈ Set.Ioo 0 T, t ^ ((n : ℝ) / 2) ≤ C * area n := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hp : ∀ y, p t x y ≤ C * t ^ (-(n : ℝ) / 2) := by
      intro y
      refine (hb t ht x y).trans (mul_le_of_le_one_right (by positivity) ?_)
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hi := integral_mono (hm t ht x).1 (integrable_const _) hp
    rw [(hm t ht x).2, integral_const, smul_eq_mul, hμ] at hi
    have heq : area n * (C * t ^ (-(n : ℝ) / 2)) =
        (C * area n) / t ^ ((n : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg ht0.le, div_eq_mul_inv]
      ring
    rw [heq] at hi
    simpa only [one_mul] using (le_div_iff₀ (Real.rpow_pos_of_pos ht0 _)).mp hi
  have ha : 0 < area n := by
    have ht : T / 2 ∈ Set.Ioo 0 T := ⟨by linarith, by linarith⟩
    have hpos : 0 < (T / 2) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos ht.1 _
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hC h)) (hpos.trans_le (bound _ ht))
  have hc : IsClosed {t : ℝ | t ^ ((n : ℝ) / 2) ≤ C * area n} :=
    isClosed_le (Real.continuous_rpow_const (by positivity)) continuous_const
  have hs : Set.Ioo 0 T ⊆ {t : ℝ | t ^ ((n : ℝ) / 2) ≤ C * area n} := fun _ ht => bound _ ht
  have hmem : T ∈ closure (Set.Ioo 0 T) := by
    rw [closure_Ioo hT.ne]
    exact ⟨hT.le, le_rfl⟩
  exact (div_le_iff₀ ha).mpr (hc.closure_subset_iff.mpr hs hmem)
