import OMAStatements.S_mo_343296

/-
Source: https://mathoverflow.net/questions/343296
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)
-/

open OMA.S_mo_343296

theorem OMA.solution : type_of% @OMA.S_mo_343296.main := by
  intro M _ σ τ α ζ c k hζ hτ hτζ hτw hσζ hσα
  have hw : σ.symm ζ ≠ 0 := by simpa using hζ
  have h1 : α = (σ.symm ζ) ^ k * σ.symm α := by
    have h := congrArg σ.symm hσα
    simpa using h
  have h3 : τ α = (σ.symm ζ) ^ k * τ (σ.symm α) := by
    conv_lhs => rw [h1]
    rw [map_mul, map_pow, hτw]
  rw [hτ] at h3
  have h4 : (σ.symm ζ) ^ k * τ (σ.symm α) = (σ.symm ζ) ^ k * (ζ * σ.symm α) := by
    rw [← h3]
    conv_lhs => rw [h1]
    ring
  have h2 : τ (σ.symm α) = ζ * σ.symm α := mul_left_cancel₀ (pow_ne_zero k hw) h4
  have h5 : ∀ n : ℕ, (τ^[n]) α = ζ ^ n * α := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_mul, map_pow, hτζ, hτ]
      ring
  exact ⟨by rw [h2, map_mul, hσζ, RingEquiv.apply_symm_apply], h5 c⟩
