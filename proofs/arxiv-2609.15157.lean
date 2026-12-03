import OMAStatements.S_arxiv_2609_15157

/-!
The radial variance equals the weighted second central moment
`∑ p ∈ P, ((p : ℝ) - μ) ^ 2 * γ p ^ 2`, where `μ = ∑ p ∈ P, (p : ℝ) * γ p ^ 2`.
Nonnegativity follows from nonnegativity of each summand, and vanishing holds
iff every `p ∈ P` equals `μ`, which (since `P` is nonempty) is equivalent to `P`
being a singleton.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_15157.main := by
  intro P γ hP hsum v
  set μ : ℝ := ∑ p ∈ P, (p : ℝ) * γ p ^ 2
  have hv_eq : v = ∑ p ∈ P, ((p : ℝ) - μ) ^ 2 * γ p ^ 2 := by
    have h1 : ∑ p ∈ P, ((p : ℝ) - μ) ^ 2 * γ p ^ 2 =
        (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - 2 * μ * (∑ p ∈ P, (p : ℝ) * γ p ^ 2) +
          μ ^ 2 * (∑ p ∈ P, γ p ^ 2) := by
      have hterm : ∀ p ∈ P, ((p : ℝ) - μ) ^ 2 * γ p ^ 2 =
          (p : ℝ) ^ 2 * γ p ^ 2 - (2 * μ) * ((p : ℝ) * γ p ^ 2) + μ ^ 2 * γ p ^ 2 := fun p _ => by
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h1, hsum]
    dsimp [v, μ]
    ring
  have hnonneg : ∀ p ∈ P, 0 ≤ ((p : ℝ) - μ) ^ 2 * γ p ^ 2 := fun p hp =>
    mul_nonneg (sq_nonneg _) (le_of_lt (hP p hp).2.2)
  refine ⟨hv_eq ▸ Finset.sum_nonneg hnonneg, ?_⟩
  constructor
  · intro hv0
    rw [hv_eq, Finset.sum_eq_zero_iff_of_nonneg hnonneg] at hv0
    have hPne : P.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne] at hsum
    obtain ⟨p₀, hp₀⟩ := hPne
    refine ⟨p₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hp₀, fun p hp => ?_⟩⟩
    have hp_eq : ((p : ℝ) - μ) ^ 2 * γ p ^ 2 = 0 := hv0 p hp
    have hp₀_eq : ((p₀ : ℝ) - μ) ^ 2 * γ p₀ ^ 2 = 0 := hv0 p₀ hp₀
    have hp_sub : (p : ℝ) = μ := by
      rcases mul_eq_zero.mp hp_eq with h | h
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
      · exact absurd h (ne_of_gt (hP p hp).2.2)
    have hp₀_sub : (p₀ : ℝ) = μ := by
      rcases mul_eq_zero.mp hp₀_eq with h | h
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)
      · exact absurd h (ne_of_gt (hP p₀ hp₀).2.2)
    exact Nat.cast_injective (hp_sub.trans hp₀_sub.symm)
  · rintro ⟨p₀, rfl⟩
    dsimp [v]
    simp only [Finset.sum_singleton] at hsum ⊢
    rw [hsum]
    ring
