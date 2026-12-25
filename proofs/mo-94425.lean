import OMAStatements.S_mo_94425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_94425.main := by
  intro G X Y _ _ _ x y ht
  constructor
  · intro h
    choose s hs using ht
    have key : ∀ a b : G, a • x = b • x → a • y = b • y := by
      intro a b hab
      have h1 : (b⁻¹ * a) • x = x := by
        rw [mul_smul, hab, inv_smul_smul]
      have h2 := h _ h1
      rw [mul_smul, inv_smul_eq_iff] at h2
      exact h2
    refine ⟨fun z => s z • y, ⟨?_, ?_⟩, ?_⟩
    · have h1 := key (s x) 1 (by rw [hs, one_smul])
      rw [one_smul] at h1
      exact h1
    · intro g z
      have h1 := key (s (g • z)) (g * s z) (by rw [hs, mul_smul, hs])
      rw [mul_smul] at h1
      exact h1
    · rintro f ⟨hf, hg⟩
      funext z
      have h1 := hg (s z) x
      rw [hs, hf] at h1
      exact h1
  · rintro ⟨f, ⟨hf, hg⟩, _⟩ g hgx
    have h1 := hg g x
    rw [hgx, hf] at h1
    exact h1.symm
