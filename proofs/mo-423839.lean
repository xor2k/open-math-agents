import OMAStatements.S_mo_423839
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423839.main) := by
  intro h
  obtain ⟨a, b, hab⟩ := h 1 0 0 (by decide) (by decide) (by decide) (0, 0, 1) (by norm_num)
  have h3 := congrArg (fun p => p.2.2) hab
  simp at h3
