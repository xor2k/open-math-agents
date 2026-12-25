import OMAStatements.S_mo_403490
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_403490

theorem sat_lift {k : ℕ} (φ : AForm k) : ∀ ρ, sat ρ (liftForm φ) ↔ sat ρ φ := by
  induction φ with
  | eq s t => intro ρ; simp only [liftForm, sat]
  | bot => intro ρ; simp only [liftForm, sat]
  | not φ ih => intro ρ; simp only [liftForm, sat, ih]
  | and φ ψ ih1 ih2 => intro ρ; simp only [liftForm, sat, ih1, ih2]
  | or φ ψ ih1 ih2 => intro ρ; simp only [liftForm, sat, ih1, ih2]
  | imp φ ψ ih1 ih2 => intro ρ; simp only [liftForm, sat, ih1, ih2]
  | all φ ih => intro ρ; simp only [liftForm, sat, ih]
  | ex φ ih => intro ρ; simp only [liftForm, sat, ih]
  | truth φ ih => intro ρ; simp only [liftForm, sat, ih]

theorem uniq (T : ∀ k : ℕ, (ℕ → ℕ) → AForm k → Prop) (hT : IsCompositionalHierarchy T)
    {k : ℕ} (φ : AForm k) : ∀ ρ, T k ρ φ ↔ sat ρ φ := by
  induction φ with
  | eq s t => intro ρ; simp only [sat, (hT _).1]
  | bot => intro ρ; simp only [sat, (hT _).2.1]
  | not φ ih => intro ρ; simp only [sat, (hT _).2.2.1, ih]
  | and φ ψ ih1 ih2 => intro ρ; simp only [sat, (hT _).2.2.2.1, ih1, ih2]
  | or φ ψ ih1 ih2 => intro ρ; simp only [sat, (hT _).2.2.2.2.1, ih1, ih2]
  | imp φ ψ ih1 ih2 => intro ρ; simp only [sat, (hT _).2.2.2.2.2.1, ih1, ih2]
  | all φ ih => intro ρ; simp only [sat, (hT _).2.2.2.2.2.2.1, ih]
  | ex φ ih => intro ρ; simp only [sat, (hT _).2.2.2.2.2.2.2.1, ih]
  | truth φ ih =>
    intro ρ
    simp only [sat]
    exact ((hT _).2.2.2.2.2.2.2.2 _ rfl ρ φ).trans (ih ρ)

end OMA_Helpers

open OMA.S_mo_403490 in
theorem OMA.solution : type_of% @OMA.S_mo_403490.main := by
  refine ⟨?_, fun T hT k ρ φ => OMA_Helpers.uniq T hT φ ρ,
    fun ρ φ => OMA_Helpers.sat_lift φ ρ, ?_, fun T h ρ φ ψ h1 h2 => (h ρ φ ψ).1 h1 h2, ?_⟩
  · intro k
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (intros; simp only [sat, not_false_eq_true]; done)
    intro m hm ρ φ
    subst hm
    simp only [sat]
  · intro k ρ φ h0 hs
    simp only [sat]
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact hs n ih
  · intro k ρ φ
    simp only [sat, OMA_Helpers.sat_lift, imp_self, and_self]
