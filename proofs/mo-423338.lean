import OMAStatements.S_mo_423338
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_423338

theorem L_zero : L 0 = ∅ := by
  unfold L
  exact Ordinal.limitRecOn_zero ..

theorem not_refl (n : ℕ) (A : Set Ordinal.{0})
    (h : IsPi (n + 1) (Formula.all (Formula.mem 0 0))) : ¬ PiReflectingOn (n + 1) 0 A := by
  intro H
  obtain ⟨γ, _, hγ, _⟩ := H (Formula.all (Formula.mem 0 0)) [] h
    (by simp [Formula.FreeBelow]) (by simp) (by
      rw [L_zero]
      intro x hx
      exact absurd hx (ZFSet.notMem_empty x))
  exact absurd hγ not_lt_zero

theorem adm_zero : Admissible 0 := by
  unfold Admissible
  rw [L_zero]
  constructor
  · intro x hx
    exact absurd hx (ZFSet.notMem_empty x)
  · rintro φ ps _ _ ⟨x, hx, _⟩
    exact absurd hx (ZFSet.notMem_empty x)
  · intro x hx
    exact absurd hx (ZFSet.notMem_empty x)
  · intro x hx
    exact absurd hx (ZFSet.notMem_empty x)
  · intro φ ps _ _ _ x hx
    exact absurd hx (ZFSet.notMem_empty x)
  · intro φ ps _ _ _ x hx
    exact absurd hx (ZFSet.notMem_empty x)

theorem pi_two : IsPi 2 (Formula.all (Formula.mem 0 0)) :=
  Levy.all (Levy.up false (Levy.up true (Levy.delta0 false trivial)))

theorem pi_three : IsPi 3 (Formula.all (Formula.mem 0 0)) :=
  Levy.all (Levy.up false (Levy.up true (Levy.up false (Levy.delta0 true trivial))))

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423338.main) := by
  intro H
  refine OMA_Helpers.not_refl 2 _ OMA_Helpers.pi_three (H 0 OMA_Helpers.adm_zero ?_)
  intro A _ hA
  exact absurd hA (OMA_Helpers.not_refl 1 A OMA_Helpers.pi_two)
