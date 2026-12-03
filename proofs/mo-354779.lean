import OMAStatements.S_mo_354779
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354779.main := by
  intro n aPlus aMinus c hpos
  constructor
  · intro h u v hu hv
    have h1 := h (u - v)
    refine le_trans h1 (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
    have := hpos i
    have hui := hu i
    have hvi := hv i
    simp only [Pi.sub_apply]
    split_ifs with hc
    · nlinarith [mul_nonneg this.2.le hvi, mul_nonneg this.1.le hvi, mul_nonneg this.1.le hui, mul_nonneg this.2.le hui, mul_nonneg hvi hui]
    · push_neg at hc
      nlinarith [mul_nonneg this.2.le hvi, mul_nonneg this.1.le hvi, mul_nonneg this.1.le hui, mul_nonneg this.2.le hui, mul_nonneg hvi hui]
  · intro h x
    have hx : (fun i => max (x i) 0) - (fun i => max (-x i) 0) = x := by
      funext i
      simp [max_zero_sub_max_neg_zero_eq_self]
    have h1 := h (fun i => max (x i) 0) (fun i => max (-x i) 0) (fun i => le_max_right _ _) (fun i => le_max_right _ _)
    rw [hx] at h1
    refine le_trans h1 (le_of_eq (congrArg _ (Finset.sum_congr rfl fun i _ => ?_)))
    by_cases hc : 0 ≤ x i
    · simp [hc, max_eq_left hc, max_eq_right (neg_nonpos.mpr hc)]
    · push_neg at hc
      simp [not_le.mpr hc, max_eq_right hc.le, max_eq_left (neg_nonneg.mpr hc.le)]
