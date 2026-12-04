import OMAStatements.S_arxiv_2011_09615

open OMA.S_arxiv_2011_09615

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09615.main := by
  intro X _ huniq K _ r hr hzero hempty ρ hρ
  have hd₀₁ : dist (r 0) (r ρ) = ρ := by
    rw [hr 0 ρ le_rfl hρ.le, zero_sub, abs_neg, abs_of_nonneg hρ.le]
  have h₂ρ : 0 < 2 * ρ := by linarith
  have hd₁₂ : dist (r ρ) (r (2 * ρ)) = ρ := by
    rw [hr ρ (2 * ρ) hρ.le h₂ρ.le, abs_of_nonpos (by linarith)]
    ring
  have hd₀₂ : dist (r 0) (r (2 * ρ)) = 2 * ρ := by
    rw [hr 0 (2 * ρ) le_rfl h₂ρ.le, zero_sub, abs_neg, abs_of_nonneg h₂ρ.le]
  have hmin (x : X) (hx : x ∈ K) (t : ℝ) (ht : 0 < t) :
      t ≤ dist x (r t) := by
    apply le_of_not_gt
    intro hlt
    have hm : x ∈ Metric.ball (r t) t ∩ K := ⟨Metric.mem_ball.mpr hlt, hx⟩
    rw [hempty t ht] at hm
    simp at hm
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxρ, hxK⟩
    have hdₓ₁ : dist x (r ρ) = ρ :=
      le_antisymm (Metric.mem_closedBall.mp hxρ) (hmin x hxK ρ hρ)
    have hdₓ₂ : dist x (r (2 * ρ)) = 2 * ρ := by
      refine le_antisymm ?_ (hmin x hxK (2 * ρ) h₂ρ)
      calc
        dist x (r (2 * ρ)) ≤ dist x (r ρ) + dist (r ρ) (r (2 * ρ)) :=
          dist_triangle _ _ _
        _ = 2 * ρ := by rw [hdₓ₁, hd₁₂]; ring
    apply huniq (r ρ) (r (2 * ρ)) x (r 0)
    · simpa only [hd₁₂] using hρ
    · rw [hdₓ₁, hd₁₂]
    · rw [hdₓ₂, hd₁₂]
    · rw [hd₀₁, hd₁₂]
    · rw [hd₀₂, hd₁₂]
  · rintro rfl
    exact ⟨Metric.mem_closedBall.mpr hd₀₁.le, hzero⟩
