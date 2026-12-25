import OMAStatements.S_mo_286023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_286023.main := by
  intro R _ _ _
  dsimp only
  let m := IsLocalRing.maximalIdeal R
  refine ⟨?_, ?_, ?_⟩
  · apply AdicCompletion.of_injective_iff.mpr
    refine ⟨fun x hx ↦ ?_⟩
    have hmem : x ∈ ⨅ n : ℕ, m ^ n := by
      rw [Ideal.mem_iInf]
      intro n
      have hn := hx n
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at hn
      exact hn
    have hbot : (⨅ n : ℕ, m ^ n) = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing m (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem
  · intro k q
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective (m ^ k • (⊤ : Submodule R R)) q
    exact ⟨AdicCompletion.of m R r, rfl⟩
  · intro α P hmon hev
    have hint : IsIntegral R α := ⟨P, hmon, hev⟩
    exact IsIntegrallyClosed.isIntegral_iff.mp hint
