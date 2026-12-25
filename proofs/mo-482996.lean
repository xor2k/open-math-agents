import OMAStatements.S_mo_482996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_482996.main := by
  intro K A _ _ _ G u hg hu v
  have hc : Continuous (fun t : K => (1 : A) + t • v) := by fun_prop
  have h0 : {t : K | (1 : A) + t • v ∈ G} ∈ nhds (0 : K) := by
    apply hc.continuousAt.preimage_mem_nhds
    simpa using hg
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp h0
  obtain ⟨t, ht, hlt⟩ := NormedField.exists_norm_lt K hε
  have hm : t ∈ Metric.ball (0 : K) ε := by simpa [Metric.mem_ball] using hlt
  have H := hu (1 + t • v) (hb hm)
  rw [mul_add, add_mul, one_mul, mul_one, mul_smul_comm, smul_mul_assoc] at H
  exact smul_right_injective A (norm_pos_iff.mp ht) (add_left_cancel H)
