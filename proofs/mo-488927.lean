import OMAStatements.S_mo_488927

namespace OMA.S_mo_488927_proof

private lemma dist_point_on_segment_left
    (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    dist (c₁ + (r₁ / (r₁ + r₂)) • (c₂ - c₁)) c₁ = (r₁ / (r₁ + r₂)) * dist c₁ c₂ := by
  have hpos : 0 ≤ r₁ / (r₁ + r₂) := div_nonneg hr₁.le (add_pos hr₁ hr₂).le
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hpos, ← dist_eq_norm,
    dist_comm]

private lemma dist_point_on_segment_right
    (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    dist (c₁ + (r₁ / (r₁ + r₂)) • (c₂ - c₁)) c₂ = (r₂ / (r₁ + r₂)) * dist c₁ c₂ := by
  have hsum : r₁ + r₂ ≠ 0 := (add_pos hr₁ hr₂).ne'
  have hpos : 0 ≤ r₂ / (r₁ + r₂) := div_nonneg hr₂.le (add_pos hr₁ hr₂).le
  have hvec : c₁ + (r₁ / (r₁ + r₂)) • (c₂ - c₁) - c₂ = (r₂ / (r₁ + r₂)) • (c₁ - c₂) := by
    have h1 : 1 - r₁ / (r₁ + r₂) = r₂ / (r₁ + r₂) := by
      field_simp
      ring
    rw [← h1]
    module
  rw [dist_eq_norm, hvec, norm_smul, Real.norm_of_nonneg hpos, ← dist_eq_norm]

end OMA.S_mo_488927_proof

theorem OMA.solution : type_of% @OMA.S_mo_488927.main := by
  intro c₁ c₂ r₁ r₂ hr₁ hr₂
  have hsum_pos : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  have hdisj : Disjoint (Metric.ball c₁ r₁) (Metric.ball c₂ r₂) ↔ r₁ + r₂ ≤ dist c₁ c₂ := by
    constructor
    · intro h
      by_contra hlt
      push_neg at hlt
      let x := c₁ + (r₁ / (r₁ + r₂)) • (c₂ - c₁)
      have hx1 : x ∈ Metric.ball c₁ r₁ := by
        rw [Metric.mem_ball, OMA.S_mo_488927_proof.dist_point_on_segment_left c₁ c₂ hr₁ hr₂]
        have : (r₁ / (r₁ + r₂)) * dist c₁ c₂ < (r₁ / (r₁ + r₂)) * (r₁ + r₂) :=
          mul_lt_mul_of_pos_left hlt (div_pos hr₁ hsum_pos)
        rwa [div_mul_cancel₀ _ hsum_pos.ne'] at this
      have hx2 : x ∈ Metric.ball c₂ r₂ := by
        rw [Metric.mem_ball, OMA.S_mo_488927_proof.dist_point_on_segment_right c₁ c₂ hr₁ hr₂]
        have : (r₂ / (r₁ + r₂)) * dist c₁ c₂ < (r₂ / (r₁ + r₂)) * (r₁ + r₂) :=
          mul_lt_mul_of_pos_left hlt (div_pos hr₂ hsum_pos)
        rwa [div_mul_cancel₀ _ hsum_pos.ne'] at this
      exact Set.disjoint_left.mp h hx1 hx2
    · intro hle
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [Metric.mem_ball] at hx1 hx2
      have htri : dist c₁ c₂ ≤ dist c₁ x + dist x c₂ := dist_triangle c₁ x c₂
      rw [dist_comm c₁ x] at htri
      linarith
  have hinter : (Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty ↔ dist c₁ c₂ ≤ r₁ + r₂ := by
    constructor
    · rintro ⟨x, hx1, hx2⟩
      rw [Metric.mem_closedBall] at hx1 hx2
      have htri : dist c₁ c₂ ≤ dist c₁ x + dist x c₂ := dist_triangle c₁ x c₂
      rw [dist_comm c₁ x] at htri
      linarith
    · intro hle
      let x := c₁ + (r₁ / (r₁ + r₂)) • (c₂ - c₁)
      refine ⟨x, ?_, ?_⟩
      · rw [Metric.mem_closedBall, OMA.S_mo_488927_proof.dist_point_on_segment_left c₁ c₂ hr₁ hr₂]
        have : (r₁ / (r₁ + r₂)) * dist c₁ c₂ ≤ (r₁ / (r₁ + r₂)) * (r₁ + r₂) :=
          mul_le_mul_of_nonneg_left hle (div_pos hr₁ hsum_pos).le
        rwa [div_mul_cancel₀ _ hsum_pos.ne'] at this
      · rw [Metric.mem_closedBall, OMA.S_mo_488927_proof.dist_point_on_segment_right c₁ c₂ hr₁ hr₂]
        have : (r₂ / (r₁ + r₂)) * dist c₁ c₂ ≤ (r₂ / (r₁ + r₂)) * (r₁ + r₂) :=
          mul_le_mul_of_nonneg_left hle (div_pos hr₂ hsum_pos).le
        rwa [div_mul_cancel₀ _ hsum_pos.ne'] at this
  refine ⟨hdisj, hinter, ?_⟩
  intro h
  have h1 : r₁ + r₂ ≤ dist c₁ c₂ := hdisj.mp h
  rw [hinter]
  constructor
  · intro h2
    exact le_antisymm h2 h1
  · intro heq
    exact heq.le
