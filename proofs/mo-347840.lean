import OMAStatements.S_mo_347840
import Mathlib

namespace OMA.H347840
theorem not_disc : ¬ DiscreteTopology ℝ := by
  intro h
  have ho : IsOpen ({0} : Set ℝ) := isOpen_discrete _
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho 0 rfl
  have h1 : (ε/2) ∈ Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith
  have := hb h1
  simp at this; linarith
end OMA.H347840

theorem OMA.solution : type_of% @OMA.S_mo_347840.main := by
  refine ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, OMA.H347840.not_disc, OMA.H347840.not_disc, ContinuousMap.id ℝ, ?_⟩
  intro X _ _ _ K hK
  simpa using hK
