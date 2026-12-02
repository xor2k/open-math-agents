import OMAStatements.S_mo_321551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hρ h x y z hxz
  have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    le_inf (sup_le_sup_left inf_le_left _) (sup_le hxz inf_le_right)
  by_contra hn
  have e1 := h (x ⊔ y) z
  have e2 := h y z
  have e3 := h x (y ⊓ z)
  have e4 := h x y
  have s1 : x ⊔ y ⊔ z = y ⊔ z := by
    apply le_antisymm
    · exact sup_le (sup_le (hxz.trans le_sup_right) le_sup_left) le_sup_right
    · exact sup_le_sup_right le_sup_right _
  have s2 : x ⊓ (y ⊓ z) = x ⊓ y := by
    rw [← inf_assoc, inf_right_comm, inf_eq_left.mpr hxz]
  rw [s1] at e1
  rw [s2] at e3
  have heq : ρ (x ⊔ (y ⊓ z)) = ρ ((x ⊔ y) ⊓ z) := by linarith
  have hne := hn
  have hlt : x ⊔ (y ⊓ z) < (x ⊔ y) ⊓ z := lt_of_le_of_ne hle hne
  exact absurd heq (ne_of_lt (hρ hlt))
