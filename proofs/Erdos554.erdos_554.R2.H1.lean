import OMAReductions.R_Erdos554_erdos_554_R2
import Mathlib

/-! If `M * a_k ≤ b_k` with `b_k > 0` eventually for every `M`, then `a_k / b_k → 0`. -/

theorem OMA.solution : OMA.R_Erdos554_erdos_554_R2.H1 := by
  intro h n hn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  obtain ⟨K, hK⟩ := h n hn M
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hpos, hle⟩ := hK k hk
  have hb : (0 : ℝ) < (SimpleGraph.multicolourGraphRamsey k (SimpleGraph.completeGraph (Fin 3)) : ℝ) := by
    exact_mod_cast hpos
  have hle' : (M : ℝ) * (SimpleGraph.multicolourGraphRamsey k (SimpleGraph.cycleGraph (2 * n + 1)) : ℝ) ≤
      (SimpleGraph.multicolourGraphRamsey k (SimpleGraph.completeGraph (Fin 3)) : ℝ) := by
    exact_mod_cast hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hb]
  have hMe : 1 < (M : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hM
    exact hM
  set a : ℝ := (SimpleGraph.multicolourGraphRamsey k (SimpleGraph.cycleGraph (2 * n + 1)) : ℝ)
  set b : ℝ := (SimpleGraph.multicolourGraphRamsey k (SimpleGraph.completeGraph (Fin 3)) : ℝ)
  have ha : 0 ≤ a := by positivity
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith [mul_pos h0 hε]
