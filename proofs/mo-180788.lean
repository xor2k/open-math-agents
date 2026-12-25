import OMAStatements.S_mo_180788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180788.main := by
  intro ι X U π f hU hf z w
  congr 1
  apply Subtype.ext
  funext i
  obtain ⟨C, hC⟩ := hU i
  refine (hf i).apply_eq_apply_of_bounded ?_ z w
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact hC (f y)
