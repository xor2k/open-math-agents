import OMAStatements.S_mo_458928
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_458928.main := by
  constructor
  · intro K V G H _ _ _ _ _ I hI ρ
    dsimp only
    constructor
    · intro g h v hv i hi
      have hconj : g⁻¹ * i * g ∈ I := by
        simpa [mul_assoc] using hI.conj_mem i hi g⁻¹
      have hprod : ((i, (1 : H)) : G × H) * (g, h) = (g, h) * (g⁻¹ * i * g, 1) := by
        apply Prod.ext <;> simp [mul_assoc]
      calc ρ (i, 1) (ρ (g, h) v) = ρ ((i, 1) * (g, h)) v := by rw [map_mul]; rfl
        _ = ρ ((g, h) * (g⁻¹ * i * g, 1)) v := by rw [hprod]
        _ = ρ (g, h) (ρ (g⁻¹ * i * g, 1) v) := by rw [map_mul]; rfl
        _ = ρ (g, h) v := by rw [hv (g⁻¹ * i * g) hconj]
    · intro g₁ g₂ h v heq hv
      have hmem : g₁⁻¹ * g₂ ∈ I := QuotientGroup.eq.mp heq
      have hprod : ((g₂, h) : G × H) = (g₁, h) * (g₁⁻¹ * g₂, 1) := by
        apply Prod.ext <;> simp [mul_assoc]
      calc ρ (g₁, h) v = ρ (g₁, h) (ρ (g₁⁻¹ * g₂, 1) v) := by rw [hv (g₁⁻¹ * g₂) hmem]
        _ = ρ ((g₁, h) * (g₁⁻¹ * g₂, 1)) v := by rw [map_mul]; rfl
        _ = ρ (g₂, h) v := by rw [← hprod]
  · intro K U V W G _ _ _ _ _ _ _ _ I ρU ρV ρW f g hfinj hex hf hg
    refine ⟨fun u₁ u₂ h ↦ hfinj h, fun v hv ↦ ⟨?_, ?_⟩⟩
    · intro hgv
      have hmem : v ∈ LinearMap.range f := by rw [hex]; exact hgv
      obtain ⟨u, hu⟩ := hmem
      refine ⟨u, fun i hi ↦ ?_, hu⟩
      apply hfinj
      rw [hf i hi u, hu, hv i hi]
    · rintro ⟨u, _, rfl⟩
      have : f u ∈ LinearMap.ker g := by rw [← hex]; exact ⟨u, rfl⟩
      exact this
