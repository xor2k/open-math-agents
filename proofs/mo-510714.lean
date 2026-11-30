import OMAStatements.S_mo_510714
import Mathlib

open CategoryTheory OMA.S_mo_510714

namespace OMA.S_mo_510714_proof

variable {C : Type*} [Category C] [Fintype C] [DecidableEq C]
  [∀ X Y : C, Fintype (X ⟶ Y)] [∀ X Y : C, DecidableEq (X ⟶ Y)]

lemma mem_witnessSources (p : ParallelPair C) (G : C) :
    G ∈ witnessSources p ↔ ∃ h : G ⟶ p.1, h ≫ p.2.2.1 ≠ h ≫ p.2.2.2 := by
  unfold witnessSources
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨A, h⟩, hh, rfl⟩
    exact ⟨h, hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨⟨G, h⟩, hh, rfl⟩

lemma mem_witnessTargets (p : ParallelPair C) (G : C) :
    G ∈ witnessTargets p ↔ ∃ h : p.2.1 ⟶ G, p.2.2.1 ≫ h ≠ p.2.2.2 ≫ h := by
  unfold witnessTargets
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨A, h⟩, hh, rfl⟩
    exact ⟨h, hh⟩
  · rintro ⟨h, hh⟩
    exact ⟨⟨G, h⟩, hh, rfl⟩

end OMA.S_mo_510714_proof

open OMA.S_mo_510714_proof in
theorem OMA.solution : type_of% @OMA.S_mo_510714.main := by
  intro C _ _ _ _ _ G
  constructor
  · rw [isSeparator_def]
    unfold generators
    rw [Finset.mem_inf]
    constructor
    · intro H X Y f g hfg
      by_contra hne
      obtain ⟨h, hh⟩ := (mem_witnessSources (⟨X, Y, (f, g)⟩ : ParallelPair C) G).1
        (H ⟨X, Y, (f, g)⟩ (by simp [distinctPairs, hne]))
      exact hh (hfg h)
    · intro H p hp
      simp only [distinctPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [mem_witnessSources]
      by_contra hcon
      push Not at hcon
      exact hp (H _ _ hcon)
  · rw [isCoseparator_def]
    unfold cogenerators
    rw [Finset.mem_inf]
    constructor
    · intro H X Y f g hfg
      by_contra hne
      obtain ⟨h, hh⟩ := (mem_witnessTargets (⟨X, Y, (f, g)⟩ : ParallelPair C) G).1
        (H ⟨X, Y, (f, g)⟩ (by simp [distinctPairs, hne]))
      exact hh (hfg h)
    · intro H p hp
      simp only [distinctPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [mem_witnessTargets]
      by_contra hcon
      push Not at hcon
      exact hp (H _ _ hcon)
