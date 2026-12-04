import OMAStatements.S_mo_58984

open OMA.S_mo_58984

theorem OMA.solution : type_of% @OMA.S_mo_58984.main := by
  intro K Γ₀ _ _ v
  constructor
  · intro x y
    constructor
    · intro h
      by_cases hx : x = 0
      · have hvy : v y = 0 :=
          le_antisymm (by simpa [hx] using h) zero_le
        have hy : y = 0 := by simpa using hvy
        exact ⟨0, by simp, by simp [hx, hy]⟩
      · have hvx : 0 < v x := pos_iff_ne_zero.mpr ((map_ne_zero v).2 hx)
        refine ⟨y / x, ?_, ?_⟩
        · rw [map_div₀]
          exact (div_le_one₀ hvx).2 h
        · field_simp
    · rintro ⟨z, hz, rfl⟩
      calc
        v (x * z) = v x * v z := map_mul v x z
        _ ≤ v x * 1 := mul_le_mul_of_nonneg_left hz zero_le
        _ = v x := mul_one _
  · intro p hp
    change p.1 + p.2 = 1 at hp
    change (v p.1 = v p.2 ∧ 1 ≤ v p.1) ∨
      (v p.1 = 1 ∧ v p.2 ≤ 1) ∨ (v p.2 = 1 ∧ v p.1 ≤ 1)
    have hsum : 1 ≤ max (v p.1) (v p.2) := by
      simpa [hp] using v.map_add p.1 p.2
    have hx : v p.1 ≤ max 1 (v p.2) := by
      have he : 1 + -p.2 = p.1 := by rw [← hp]; abel
      simpa [he] using v.map_add 1 (-p.2)
    have hy : v p.2 ≤ max 1 (v p.1) := by
      have he : 1 + -p.1 = p.2 := by rw [← hp]; abel
      simpa [he] using v.map_add 1 (-p.1)
    rcases lt_trichotomy (v p.1) (v p.2) with h | h | h
    · rw [max_eq_right h.le] at hsum
      have h₂ : v p.2 ≤ 1 := (le_max_iff.mp hy).resolve_right (not_le_of_gt h)
      exact Or.inr (Or.inr ⟨le_antisymm h₂ hsum, h.le.trans h₂⟩)
    · rw [h, max_self] at hsum
      exact Or.inl ⟨h, h.symm ▸ hsum⟩
    · rw [max_eq_left h.le] at hsum
      have h₁ : v p.1 ≤ 1 := (le_max_iff.mp hx).resolve_right (not_le_of_gt h)
      exact Or.inr (Or.inl ⟨le_antisymm h₁ hsum, h.le.trans h₁⟩)
