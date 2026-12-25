import OMAStatements.S_mo_195742
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_195742.main := by
  refine ⟨?_, ?_⟩
  · intro DF a0 a1 b0 b1 b0' b1' c h
    have hneg : DF a0 a1 (-b0) (-b1) = -DF a0 a1 b0 b1 := by
      simp only [DF]; ring
    refine ⟨?_, ?_, hneg, ?_⟩
    · simp only [DF]; congr 1; ring
    · simp only [DF]; ring
    · intro h1 h2
      rw [hneg] at h2
      linarith
  · intro ι s μ x hμ
    have key : ∀ b : ℝ, ∑ i ∈ s, μ i * (x i - b) = ∑ i ∈ s, μ i * x i - (∑ i ∈ s, μ i) * b := by
      intro b
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine ⟨⟨(∑ i ∈ s, μ i * x i) / (∑ i ∈ s, μ i), ?_, ?_⟩, ?_⟩
    · show ∑ i ∈ s, μ i * (x i - _) = 0
      rw [key, mul_div_cancel₀ _ hμ.ne', sub_self]
    · intro b hb
      have hb' : ∑ i ∈ s, μ i * (x i - b) = 0 := hb
      rw [key] at hb'
      rw [eq_div_iff hμ.ne']
      linarith
    · rw [div_eq_zero_iff]
      exact ⟨Or.inl, fun h => h.resolve_right hμ.ne'⟩
