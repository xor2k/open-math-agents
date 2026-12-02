import OMAStatements.S_mo_400809
import Mathlib

open Set

namespace OMA.H400809

lemma eq (t : ℝ) (h0 : 0 ≤ t) : OMA.S_mo_400809.A \ OMA.S_mo_400809.B t = Ioc t 1 ×ˢ Icc (0:ℝ) 1 := by
  ext ⟨x, y⟩
  simp only [OMA.S_mo_400809.A, OMA.S_mo_400809.B, mem_sdiff, mem_prod, mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨?_, h2⟩, h3⟩
    by_contra hh
    exact h4 ⟨⟨h1, by linarith⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨⟨by linarith, h2⟩, h3⟩, ?_⟩
    rintro ⟨⟨_, h5⟩, _⟩
    linarith

lemma fr (t : ℝ) (h0 : 0 ≤ t) (ht : t < 1) (x y : ℝ) (hx : x = t ∨ x = 1) (hx' : t ≤ x ∧ x ≤ 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    (x, y) ∈ frontier (OMA.S_mo_400809.A \ OMA.S_mo_400809.B t) := by
  rw [eq t h0, frontier, closure_prod_eq, interior_prod_eq, closure_Ioc ht.ne, closure_Icc,
    interior_Ioc, interior_Icc]
  refine ⟨⟨hx', hy⟩, ?_⟩
  rintro ⟨h1, _⟩
  rcases hx with rfl | rfl
  · exact lt_irrefl _ h1.1
  · exact lt_irrefl _ h1.2

end OMA.H400809

theorem OMA.solution : type_of% @OMA.S_mo_400809.main := by
  intro t h₀ h₁
  refine ⟨t, 0, 1 - t, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.H400809.fr t h₀ h₁ _ _ (Or.inl rfl) ⟨le_rfl, h₁.le⟩ ⟨le_rfl, by norm_num⟩
  · have := OMA.H400809.fr t h₀ h₁ 1 0 (Or.inr rfl) ⟨h₁.le, le_rfl⟩ ⟨le_rfl, by norm_num⟩
    simpa using this
  · exact OMA.H400809.fr t h₀ h₁ _ _ (Or.inl rfl) ⟨le_rfl, h₁.le⟩ ⟨by linarith, by linarith⟩
  · have := OMA.H400809.fr t h₀ h₁ 1 (1 - t) (Or.inr rfl) ⟨h₁.le, le_rfl⟩ ⟨by linarith, by linarith⟩
    simpa using this
  · simp only [OMA.S_mo_400809.B, mem_prod, mem_Icc, not_and]
    intro h
    linarith [h.2]
