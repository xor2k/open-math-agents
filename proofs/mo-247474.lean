import OMAStatements.S_mo_247474

open CategoryTheory HomotopicalAlgebra
open OMA.S_mo_247474 (delta distance)

namespace OMA.S_mo_247474

private theorem delta_nonneg {α : Sort*} (a b : α) : 0 ≤ delta a b := by
  classical
  by_cases h : a = b <;> simp [delta, h]

private theorem delta_zero {α : Sort*} (a b : α) : delta a b = 0 ↔ a = b := by
  classical
  by_cases h : a = b <;> simp [delta, h]

private theorem delta_symm {α : Sort*} (a b : α) : delta a b = delta b a := by
  classical
  simp only [delta, eq_comm (a := b) (b := a)]

private theorem delta_triangle {α : Sort*} (a b c : α) :
    delta a c ≤ delta a b + delta b c := by
  classical
  by_cases hac : a = c
  · rw [(delta_zero a c).2 hac]
    exact add_nonneg (delta_nonneg a b) (delta_nonneg b c)
  · by_cases hab : a = b <;> by_cases hbc : b = c <;>
      norm_num [delta, hab, hac, hbc]

end OMA.S_mo_247474

open OMA.S_mo_247474

theorem OMA.solution : type_of% @OMA.S_mo_247474.main := by
  intro C _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    unfold distance
    exact add_nonneg (add_nonneg (delta_nonneg _ _) (delta_nonneg _ _)) (delta_nonneg _ _)
  · intro a b
    constructor
    · intro h
      unfold distance at h
      have hw := delta_nonneg a.categoryWithWeakEquivalences b.categoryWithWeakEquivalences
      have hc := delta_nonneg a.categoryWithCofibrations b.categoryWithCofibrations
      have hf := delta_nonneg a.categoryWithFibrations b.categoryWithFibrations
      have ew := (delta_zero _ _).mp (show _ = 0 from le_antisymm (by linarith) hw)
      have ec := (delta_zero _ _).mp (show _ = 0 from le_antisymm (by linarith) hc)
      have ef := (delta_zero _ _).mp (show _ = 0 from le_antisymm (by linarith) hf)
      cases a
      cases b
      cases ew
      cases ec
      cases ef
      rfl
    · rintro rfl
      unfold distance
      simp [delta]
  · intro a b
    unfold distance
    rw [delta_symm a.categoryWithWeakEquivalences, delta_symm a.categoryWithCofibrations,
      delta_symm a.categoryWithFibrations]
  · intro a b c
    unfold distance
    have hw := delta_triangle a.categoryWithWeakEquivalences b.categoryWithWeakEquivalences
      c.categoryWithWeakEquivalences
    have hc := delta_triangle a.categoryWithCofibrations b.categoryWithCofibrations
      c.categoryWithCofibrations
    have hf := delta_triangle a.categoryWithFibrations b.categoryWithFibrations
      c.categoryWithFibrations
    linarith
