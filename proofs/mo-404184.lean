import OMAStatements.S_mo_404184
import Mathlib.Tactic.Abel

open OMA.S_mo_404184

theorem OMA.solution : type_of% @OMA.S_mo_404184.main := by
  intro k A _ _ _ m
  have deriv (d : A →ₗ[k] A) :
      (∀ a b : A, gerstenhaber10 m d a b = 0) ↔
      (∀ a b : A, d (m a b) = m (d a) b + m a (d b)) := by
    constructor
    · intro h a b
      exact (sub_eq_zero.mp (h a b)).symm
    · intro h a b
      exact sub_eq_zero.mpr (h a b).symm
  refine ⟨deriv, ?_, ?_⟩
  · intro d₁ d₂ h₁ h₂
    have e₁ := (deriv d₁).mp h₁
    have e₂ := (deriv d₂).mp h₂
    apply (deriv _).mpr
    intro a b
    simp only [commBracket, LinearMap.sub_apply, LinearMap.comp_apply,
      e₁, e₂, map_add, map_sub]
    abel
  · intro d₁ d₂ d₃
    apply LinearMap.ext
    intro a
    simp only [commBracket, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.zero_apply, map_sub]
    abel
