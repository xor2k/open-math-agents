import OMAStatements.S_mo_401631
import Mathlib
open OMA.S_mo_401631

theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  intro v
  have hv : ∀ x : ℝ, v x = 1 / (1 + if 0 < Real.sin x then 1 else 0) := fun _ => rfl
  have hlip : LipschitzWith 1 Real.sin := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun x => (Real.hasDerivAt_sin x).differentiableAt) ?_
    intro x
    rw [(Real.hasDerivAt_sin x).deriv, ← NNReal.coe_le_coe]
    push_cast
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one x
  have hbound : ∀ x : ℝ, |Real.sin x| ≤ 1 := Real.abs_sin_le_one
  have hv0 : v 0 = 1 := by
    rw [hv, Real.sin_zero, if_neg (lt_irrefl (0 : ℝ))]
    norm_num
  have htend : Filter.Tendsto v (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 / 2 : ℝ)) := by
    have hev : Filter.EventuallyEq (nhdsWithin (0 : ℝ) (Set.Ioi 0)) v (fun _ : ℝ => (1 / 2 : ℝ)) := by
      refine Filter.eventually_of_mem
        (Filter.inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds Real.pi_pos))) ?_
      intro x hx
      have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
      rw [hv, if_pos hsin]
      norm_num
    exact (Filter.tendsto_congr' hev).mpr tendsto_const_nhds
  have hnotcont : ¬ ContinuousAt v 0 := by
    intro hc
    rcases Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num) with ⟨δ, hδ, h⟩
    let x : ℝ := min (δ / 2) (Real.pi / 2)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hx_pos : 0 < x := lt_min (by linarith) (by linarith)
    have hx_lt_delta : x < δ := lt_of_le_of_lt (min_le_left (δ / 2) (Real.pi / 2)) (by linarith)
    have hx_lt_pi : x < Real.pi := lt_of_le_of_lt (min_le_right (δ / 2) (Real.pi / 2)) (by linarith)
    have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
      exact hx_lt_delta
    have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos hx_lt_pi
    have hvx : v x = 1 / 2 := by
      rw [hv, if_pos hsin]
      norm_num
    have hlt : dist (v x) (v 0) < 1 / 2 := @h x hdist
    have hlt' : |(1 / 2 : ℝ) - 1| < 1 / 2 := by
      rwa [hvx, hv0, Real.dist_eq] at hlt
    exact (by norm_num : ¬ |(1 / 2 : ℝ) - 1| < 1 / 2) hlt'
  exact ⟨hlip, hbound, hv0, htend, hnotcont⟩
