import OMAStatements.S_mo_121310
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_121310.main := by
  intro X Z h m hm
  constructor
  · intro H
    choose x hx using fun n : ℕ => H n (1 / ((n : ℝ) + 1)) (by positivity)
    have ht : Filter.Tendsto (fun n => h (x n)) Filter.atTop (nhds m) := by
      have h1 : Filter.Tendsto (fun n : ℕ => m + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds m) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add m
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun n => hm (x n)) (fun n => (hx n).2.le)
    refine ⟨x, ?_, ht, ?_⟩
    · intro i
      filter_upwards [Filter.eventually_ge_atTop i] with n hn
      exact (hx n).1 i hn
    · rintro ⟨δ, hδ, hy⟩
      filter_upwards [ht.eventually (gt_mem_nhds (show m < m + δ by linarith))] with n hn
      rcases hy (x n) with h2 | h2
      · exact h2
      · exact absurd hn (not_lt.mpr h2)
  · rintro ⟨x, hx, ht, -⟩ n ε hε
    have h1 : ∀ᶠ k in Filter.atTop, ∀ i ∈ Set.Iic n, x k ∉ Z i :=
      (Filter.eventually_all_finite (Set.finite_Iic n)).2 (fun i _ => hx i)
    obtain ⟨k, hk1, hk2⟩ :=
      (h1.and (ht.eventually (gt_mem_nhds (show m < m + ε by linarith)))).exists
    exact ⟨x k, fun i hi => hk1 i hi, hk2⟩
