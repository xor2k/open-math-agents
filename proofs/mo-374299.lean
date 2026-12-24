import OMAStatements.S_mo_374299
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_374299.main := by
  intro G _ _ d hd hmul hu
  obtain ⟨u, hu⟩ := hu
  refine ⟨?_, ?_⟩
  · intro z g h
    simp only [OMA.S_mo_374299.coeff, hmul]
    exact zpow_add₀ (Circle.coe_ne_zero z) _ _
  · intro I l a z
    constructor
    · intro ht K hK ε hε
      have hfin : (d '' K).Finite := (hK.image hd).finite_of_discrete
      have key : ∀ᶠ i in l, ∀ n ∈ d '' K, dist ((a i : ℂ) ^ n) ((z : ℂ) ^ n) < ε := by
        rw [Filter.eventually_all_finite hfin]
        intro n _
        exact (Metric.tendsto_nhds.mp (ht.zpow₀ n (Or.inl (Circle.coe_ne_zero z)))) ε hε
      filter_upwards [key] with i hi g hg c hc
      have h1 := hi (d g) ⟨g, hg, rfl⟩
      simp only [OMA.S_mo_374299.coeff]
      rw [dist_eq_norm] at h1 ⊢
      rw [← sub_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hc) h1
    · intro h
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [h {u} isCompact_singleton ε hε] with i hi
      have h1 := hi u rfl 1 (by simp)
      simpa [OMA.S_mo_374299.coeff, hu] using h1
