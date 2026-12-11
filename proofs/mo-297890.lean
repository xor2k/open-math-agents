import OMAStatements.S_mo_297890
open Filter Topology OMA.S_mo_297890

theorem OMA.solution : type_of% @OMA.S_mo_297890.main := by
  refine ⟨fun a t => ?_, fun e he hlim a => ⟨fun u hu c hc => ?_, ⟨fun _ => a, tendsto_const_nhds, ?_⟩⟩⟩
  · unfold path
    simpa using (hasDerivAt_id t).const_mul a
  · have key : ∀ᶠ n in atTop, |u n| ≤ 1 + e n → c < (u n)^2 := by
      by_cases ha : |a| ≤ 1
      · simp only [cost, path, mul_one, add_zero, ha, if_true] at hc
        have hc' : c < a^2 := WithTop.coe_lt_coe.mp hc
        have : Tendsto (fun n => (u n)^2) atTop (𝓝 (a^2)) := hu.pow 2
        filter_upwards [this.eventually (lt_mem_nhds hc')] with n hn _ using hn
      · have ha : 1 < |a| := lt_of_not_ge ha
        have h1 : Tendsto (fun n => |u n| - (1 + e n)) atTop (𝓝 (|a| - (1+0))) :=
          (hu.abs).sub (tendsto_const_nhds.add hlim)
        have h2 : (0:ℝ) < |a| - (1+0) := by linarith
        filter_upwards [h1.eventually (lt_mem_nhds h2)] with n hn h
        exact absurd h (by linarith)
    filter_upwards [key] with n hn
    unfold cost path
    split_ifs with h
    · simp at h; exact WithTop.coe_lt_coe.mpr (hn h)
    · exact WithTop.coe_lt_top c
  · by_cases ha : |a| ≤ 1
    · filter_upwards with n
      have : |a| ≤ 1 + e n := by linarith [he n]
      simp [cost, path, ha, this]
    · have h2 : Tendsto (fun n => 1 + e n) atTop (𝓝 (1+0)) := tendsto_const_nhds.add hlim
      have ha' : 1 < |a| := lt_of_not_ge ha
      filter_upwards [h2.eventually (gt_mem_nhds (show (1:ℝ)+0 < |a| by linarith))] with n hn
      have : ¬ |a| ≤ 1 + e n := by linarith
      simp [cost, path, this, ha]
