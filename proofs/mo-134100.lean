import OMAStatements.S_mo_134100
import Mathlib

open Filter Topology OMA.S_mo_134100 in
theorem OMA.solution : type_of% @OMA.S_mo_134100.main := by
  intro E _ _ _ T A h hT _ ⟨C, hC⟩ hs
  have hdist : ∀ n, dist (prefixProduct A n h) (prefixProduct A (n+1) h) ≤ C * ‖A n h - T h‖ := by
    intro n
    have e : prefixProduct A (n+1) h - prefixProduct A n h = prefixProduct A n (A n h - T h) := by
      simp only [prefixProduct, ContinuousLinearMap.comp_apply, map_sub, hT]
    rw [dist_comm, dist_eq_norm, e]
    calc ‖prefixProduct A n (A n h - T h)‖ ≤ ‖prefixProduct A n‖ * ‖A n h - T h‖ :=
          (prefixProduct A n).le_opNorm _
      _ ≤ C * ‖A n h - T h‖ := mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)
  have hsum : Summable (fun n => dist (prefixProduct A n h) (prefixProduct A (n+1) h)) :=
    Summable.of_nonneg_of_le (fun n => dist_nonneg) hdist (hs.mul_left C)
  have hcs : CauchySeq (fun n => prefixProduct A n h) := cauchySeq_of_summable_dist hsum
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨l, ?_⟩
  have hl' : Tendsto (fun n => prefixProduct A (n+1) h) atTop (𝓝 l) := hl.comp (tendsto_add_atTop_nat 1)
  exact hl'.cesaro_smul
