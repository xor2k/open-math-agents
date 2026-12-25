import OMAStatements.S_mo_420148
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420148.main := by
  intro K G Γ H _ _ _ _ _ ρG ρΓ hcomm
  constructor
  · intro π _ _ ρπ
    dsimp only
    let HomG : Submodule K (π →ₗ[K] H) :=
      { carrier := {φ | ∀ (g : G) (v : π), φ (ρπ g v) = ρG g (φ v)}
        add_mem' := fun hx hy g v ↦ by simp only [LinearMap.add_apply, hx g v, hy g v, map_add]
        zero_mem' := fun g v ↦ by simp
        smul_mem' := fun r _ hx g v ↦ by simp only [LinearMap.smul_apply, hx g v, map_smul] }
    let act : Γ →* Module.End K HomG :=
      { toFun := fun γ ↦
          { toFun := fun φ ↦ ⟨(ρΓ γ).comp φ.1, fun g v ↦ by
              change ρΓ γ (φ.1 (ρπ g v)) = ρG g (ρΓ γ (φ.1 v))
              rw [φ.2 g v, hcomm g γ (φ.1 v)]⟩
            map_add' := fun φ₁ φ₂ ↦ Subtype.ext (by ext v; exact map_add (ρΓ γ) (φ₁.1 v) (φ₂.1 v))
            map_smul' := fun r φ ↦ Subtype.ext (by ext v; exact map_smul (ρΓ γ) r (φ.1 v)) }
        map_one' := by
          ext φ v; change ρΓ 1 (φ.1 v) = φ.1 v; rw [map_one]; rfl
        map_mul' := fun γ₁ γ₂ ↦ by
          ext φ v; change ρΓ (γ₁ * γ₂) (φ.1 v) = ρΓ γ₁ (ρΓ γ₂ (φ.1 v)); rw [map_mul]; rfl }
    exact ⟨act, fun _ _ _ ↦ rfl⟩
  · intro π₁ π₂ π₃ _ _ _ _ _ _ ρ₁ ρ₂ ρ₃ α β hα hβ φ hφ
    refine ⟨fun g v ↦ ?_, fun g v ↦ ?_, rfl, rfl, fun _ ↦ rfl⟩
    · change φ (β (ρ₂ g v)) = ρG g (φ (β v)); rw [hβ, hφ]
    · change φ (β (α (ρ₁ g v))) = ρG g (φ (β (α v))); rw [hα, hβ, hφ]
