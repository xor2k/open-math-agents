import OMAStatements.S_mo_353651
import Mathlib

open AlgebraicGeometry CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353651.main) := by
  intro h
  obtain ⟨U, hp, hq, f, hne⟩ := h (K := ULift ℚ) (Spec (.of (ULift ℚ))) (𝟙 _) inferInstance
    inferInstance inferInstance inferInstance (𝟙 _) (𝟙 _) (by simp) (by simp)
  exact hne rfl
