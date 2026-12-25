import OMAStatements.S_mo_423517
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_423517

theorem mem_M (Γ : Set (Ordinal.{0} → Set Ordinal.{0} → Prop)) (P : Set Ordinal.{0})
    (ξ κ : Ordinal.{0}) :
    κ ∈ M Γ P ξ ↔ κ ∈ P ∧ ∀ β, β < ξ → Indescribable Γ (M Γ P β) κ := by
  rw [M]
  rfl

theorem le_of_mem (Γ : Set (Ordinal.{0} → Set Ordinal.{0} → Prop)) (P : Set Ordinal.{0})
    (hT : (fun _ _ => True) ∈ Γ) (κ : Ordinal.{0}) : ∀ ξ, κ ∈ M Γ P ξ → ξ ≤ κ := by
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro ξ h
    by_contra hlt
    obtain ⟨π, hπ, hlt', -⟩ :=
      ((mem_M Γ P ξ κ).1 h).2 κ (not_le.1 hlt) _ hT ∅ trivial
    exact absurd (ih π hlt' κ hπ) (not_le.2 hlt')

theorem collapse (Γ : Set (Ordinal.{0} → Set Ordinal.{0} → Prop)) (P : Set Ordinal.{0})
    (β ξ : Ordinal.{0}) (hβ : β < ξ) (κ : Ordinal.{0}) (hκ : κ ∈ M Γ P ξ)
    (φ : Ordinal.{0} → Set Ordinal.{0} → Prop) (hφ : φ ∈ Γ) (A : Set Ordinal.{0})
    (h : φ κ (A ∩ Set.Iio κ)) :
    ∃ π, IsLeast {ρ | ρ ∈ M Γ P β ∧ φ ρ (A ∩ Set.Iio ρ)} π ∧ π < κ ∧
      π ∉ M Γ P (Order.succ β) := by
  obtain ⟨π, hπ, hlt, hp⟩ := ((mem_M Γ P ξ κ).1 hκ).2 β hβ φ hφ A h
  have hne : {ρ | ρ ∈ M Γ P β ∧ φ ρ (A ∩ Set.Iio ρ)}.Nonempty := ⟨π, hπ, hp⟩
  have hL := isLeast_csInf hne
  refine ⟨_, hL, lt_of_le_of_lt (hL.2 ⟨hπ, hp⟩) hlt, fun hmem => ?_⟩
  obtain ⟨ρ, hρ, hρlt, hρp⟩ :=
    ((mem_M Γ P _ _).1 hmem).2 β (Order.lt_succ β) φ hφ A hL.1.2
  exact absurd (hL.2 ⟨hρ, hρp⟩) (not_le.2 hρlt)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_423517.main := by
  intro Γ P hT
  refine ⟨⟨?_, ?_, fun ξ κ h => le_of_mem Γ P hT κ ξ h⟩,
    fun β ξ hβ κ hκ φ hφ A h => collapse Γ P β ξ hβ κ hκ φ hφ A h, ?_⟩
  · ext κ
    rw [mem_M]
    exact ⟨fun h => h.1, fun h => ⟨h, fun β hβ => absurd hβ not_lt_zero⟩⟩
  · intro β ξ hle κ h
    rw [mem_M] at h ⊢
    exact ⟨h.1, fun γ hγ => h.2 γ (lt_of_lt_of_le hγ hle)⟩
  · intro Δ hE κ hP hκ
    have key : ∀ ξ, ξ ≤ κ → κ ∈ OMA.S_mo_423517.M Γ P ξ := by
      intro ξ
      induction ξ using WellFoundedLT.induction with
      | ind ξ ih =>
        intro hle
        rw [mem_M]
        refine ⟨hP, fun β hβ φ hφ A h => ?_⟩
        have hβκ := lt_of_lt_of_le hβ hle
        obtain ⟨ψ, hψ, B, hB⟩ := hE φ hφ A β
        obtain ⟨π, hπ, hlt, hp⟩ := hκ ψ hψ B ((hB κ hP).2 ⟨hβκ, h, ih β hβ hβκ.le⟩)
        obtain ⟨-, h1, h2⟩ := (hB π hπ).1 hp
        exact ⟨π, h2, hlt, h1⟩
    refine ⟨key, fun β hβ => ?_⟩
    obtain ⟨π, hL, hlt, hn⟩ := collapse Γ P β κ hβ κ (key κ le_rfl) _ hT ∅ trivial
    exact ⟨π, hlt, hL.1.1, hn⟩
