import OMAStatements.S_mo_125193
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_125193.main := by
  intro D hpi hc
  have h0 : ∀ l θ, D l θ = 0 := by
    intro l θ
    have h := map_real_smul (D l) (hc l) (θ / Real.pi) Real.pi
    rw [hpi l, smul_zero, smul_eq_mul, div_mul_cancel₀ _ Real.pi_ne_zero] at h
    exact h
  refine ⟨h0, ?_⟩
  intro m length angle L hL
  simp only [h0, Finset.sum_const_zero] at hL
  exact (tendsto_nhds_unique hL tendsto_const_nhds)
