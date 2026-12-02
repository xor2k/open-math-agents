import OMAStatements.S_mo_145852
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145852.main := by
  intro n x hx
  refine ⟨fun i => ?_, ?_⟩
  · rw [sub_add_cancel, one_div, inv_inv]
  · constructor <;> intro h i
    · have h1 : 1 ≤ 1 / x i := sub_nonneg.mp (h i)
      simpa using (le_div_iff₀ (hx i)).mp h1
    · exact sub_nonneg.mpr (one_le_one_div (hx i) (h i))
