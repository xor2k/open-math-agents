import OMAStatements.S_mo_225763
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225763.main := by
  refine ⟨fun i ↦ ⟨by ring, by ring⟩, ?_, ?_⟩
  · intro L₁ L₂ V₁ V₂ _ _ _ _ _ _ ι₁ ι₂ Φ hι₁ hι₂
    constructor
    · rintro ⟨ψ, hψ⟩
      refine ⟨fun x ↦ ⟨ψ x, hψ x⟩, fun y ↦ ⟨ψ.symm y, ?_⟩⟩
      apply Φ.injective
      rw [Φ.apply_symm_apply, ← hψ (ψ.symm y), ψ.apply_symm_apply]
    · rintro ⟨hfwd, hbwd⟩
      let toF : L₁ → L₂ := fun x ↦ (hfwd x).choose
      let invF : L₂ → L₁ := fun y ↦ (hbwd y).choose
      have hto : ∀ x, ι₂ (toF x) = Φ (ι₁ x) := fun x ↦ (hfwd x).choose_spec
      have hinv : ∀ y, ι₁ (invF y) = Φ.symm (ι₂ y) := fun y ↦ (hbwd y).choose_spec
      refine ⟨{
        toFun := toF
        invFun := invF
        left_inv := fun x ↦ hι₁ (by rw [hinv, hto, Φ.symm_apply_apply])
        right_inv := fun y ↦ hι₂ (by rw [hto, hinv, Φ.apply_symm_apply])
        map_add' := fun x₁ x₂ ↦ hι₂ (by rw [hto, map_add, map_add, map_add, hto, hto])
        map_smul' := fun n x ↦ hι₂ (by
          rw [hto, map_smul, map_zsmul, map_zsmul, RingHom.id_apply, hto])
      }, hto⟩
  · let Φ : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
      { toFun := fun v i ↦ if i = 0 then v 0 + v 1 else v 0 - v 1
        invFun := fun v i ↦ if i = 0 then (v 0 + v 1) / 2 else (v 0 - v 1) / 2
        left_inv := fun v ↦ by ext i; fin_cases i <;> dsimp <;> ring
        right_inv := fun v ↦ by ext i; fin_cases i <;> dsimp <;> ring
        map_add' := fun u v ↦ by ext i; fin_cases i <;> dsimp <;> ring
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> dsimp <;> ring }
    refine ⟨Φ, fun v ↦ by dsimp [Φ]; ring, fun x ↦ ?_, ?_⟩
    · refine ⟨fun i ↦ if i = 0 then x 0 + x 1 else x 0 - x 1, ?_⟩
      ext i; fin_cases i <;> dsimp [Φ] <;> push_cast <;> rfl
    · rintro ⟨ψ, hψ⟩
      let e0 : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
      have h := hψ (ψ.symm e0)
      rw [ψ.apply_symm_apply] at h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      dsimp [Φ, e0] at h0 h1
      have hsum : (2 : ℤ) * ψ.symm e0 0 = 1 := by
        have hq : ((2 * ψ.symm e0 0 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
        exact_mod_cast hq
      omega
