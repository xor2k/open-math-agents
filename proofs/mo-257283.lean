import OMAStatements.S_mo_257283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_257283.main := by
  intro m n A b hb
  have hcont : Continuous (OMA.S_mo_257283.outputNorm A) := by
    unfold OMA.S_mo_257283.outputNorm
    refine continuous_finset_sum _ fun i _ => ?_
    refine continuous_norm.comp ?_
    have : Continuous (fun x : EuclideanSpace ℂ (Fin n) => (A.mulVec (WithLp.ofLp x)) i) := by
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finset_sum _ fun j _ => ?_
      exact continuous_const.mul ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))
    exact this
  have hK : IsCompact {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b} := by
    have := isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) b
    simpa [Metric.closedBall, dist_zero_right] using this
  have h0 : (0 : EuclideanSpace ℂ (Fin n)) ∈ {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b} := by
    simpa using hb
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn ⟨0, h0⟩ hcont.continuousOn
  refine ⟨x₀, hx₀, ?_⟩
  have hnn : ∀ x, 0 ≤ OMA.S_mo_257283.outputNorm A x := fun x =>
    Finset.sum_nonneg fun i _ => norm_nonneg _
  have hz : OMA.S_mo_257283.outputNorm A 0 = 0 := by
    simp [OMA.S_mo_257283.outputNorm]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hnn x, hmax hx⟩
  · have hconn : IsPreconnected {x : EuclideanSpace ℂ (Fin n) | ‖x‖ ≤ b} := by
      have := (convex_closedBall (0 : EuclideanSpace ℂ (Fin n)) b).isPreconnected
      simpa [Metric.closedBall, dist_zero_right] using this
    have := hconn.intermediate_value h0 hx₀ hcont.continuousOn
    rw [hz] at this
    exact this
