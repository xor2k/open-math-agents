import OMAStatements.S_mo_297890

open Filter Topology OMA.S_mo_297890

theorem OMA.solution : type_of% @OMA.S_mo_297890.main := by
  refine ⟨?_, ?_⟩
  · intro a t
    have h := (hasDerivAt_id t).const_mul a
    rw [mul_one] at h
    exact h
  · intro e he he₀ a
    have hbound : Tendsto (fun n => 1 + e n) atTop (𝓝 1) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add he₀
    have eventually_infeasible (ha : 1 < |a|) (u : ℕ → ℝ)
        (hu : Tendsto u atTop (𝓝 a)) :
        ∀ᶠ n in atTop, 1 + e n < |u n| :=
      hbound.eventually_lt hu.abs ha
    refine ⟨?_, ?_⟩
    · intro u hu c hc
      by_cases ha : |a| ≤ 1
      · have hca : c < a ^ 2 := by
          simpa only [cost, path, mul_one, add_zero, if_pos ha, WithTop.coe_lt_coe] using hc
        have hsq : Tendsto (fun n => u n ^ 2) atTop (𝓝 (a ^ 2)) := hu.pow 2
        filter_upwards [tendsto_const_nhds.eventually_lt hsq hca] with n hn
        simp only [cost, path, mul_one]
        split
        · exact WithTop.coe_lt_coe.mpr hn
        · exact WithTop.coe_lt_top c
      · filter_upwards [eventually_infeasible (lt_of_not_ge ha) u hu] with n hn
        simpa only [cost, path, mul_one, if_neg hn.not_ge] using WithTop.coe_lt_top c
    · refine ⟨fun _ => a, tendsto_const_nhds, ?_⟩
      by_cases ha : |a| ≤ 1
      · refine Filter.Eventually.of_forall fun n => ?_
        have hn : |a| ≤ 1 + e n := by linarith [he n]
        simp only [cost, path, mul_one, add_zero, if_pos ha, if_pos hn]
      · filter_upwards [eventually_infeasible (lt_of_not_ge ha) (fun _ => a)
          tendsto_const_nhds] with n hn
        simp only [cost, path, mul_one, add_zero, if_neg ha, if_neg hn.not_ge]
