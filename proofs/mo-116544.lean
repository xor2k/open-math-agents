import OMAStatements.S_mo_116544

theorem OMA.solution : type_of% @OMA.S_mo_116544.main := by
  intro φ hzero hone hfun hmul
  have hp (x : ℕ) : φ x (2 ^ x) := by
    induction x with
    | zero => exact hzero
    | succ x ih =>
        rw [Nat.pow_succ]
        exact hmul x 1 (2 ^ x) 2 ih hone
  have hchar (x y : ℕ) : φ x y ↔ y = 2 ^ x := by
    constructor
    · intro hy
      exact hfun x y (2 ^ x) hy (hp x)
    · rintro rfl
      exact hp x
  refine ⟨hchar, ?_⟩
  intro x₁ x₂ y₁ y₂ hx hy₁ hy₂
  rw [(hchar x₁ y₁).mp hy₁, (hchar x₂ y₂).mp hy₂]
  exact Nat.pow_le_pow_right (by decide) hx
