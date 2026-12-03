import OMAStatements.S_mo_342268
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342268.main := by
  intro N hN χ
  have : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne N)⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) N
  refine ⟨χ.comp (hζ₀.autToPow ℚ), ?_, ?_⟩
  · intro ζ hζ σ a hσζ
    obtain ⟨b, -, hb⟩ := hζ.eq_pow_of_pow_eq_one hζ₀.pow_eq_one
    have h1 : ζ₀ ^ (hζ₀.autToPow ℚ σ : ZMod N).val = ζ₀ ^ (a : ZMod N).val := by
      rw [hζ₀.autToPow_spec ℚ σ, ← hb, map_pow, hσζ, ← pow_mul, mul_comm, pow_mul]
    exact congrArg χ (Units.ext (ZMod.val_injective N (hζ₀.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h1)))
  · intro ρ' hρ'
    exact MonoidHom.ext fun σ => hρ' ζ₀ hζ₀ σ (hζ₀.autToPow ℚ σ) (hζ₀.autToPow_spec ℚ σ).symm
