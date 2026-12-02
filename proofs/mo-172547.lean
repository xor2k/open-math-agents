import OMAStatements.S_mo_172547
import Mathlib

open OMA.S_mo_172547 in
theorem OMA.solution : type_of% @OMA.S_mo_172547.main := by
  rintro ⟨C, hC, h⟩
  have hh := h (fun _ => 1) ⟨contDiff_const, fun x => rfl⟩
  have e1 : h1 (fun _ => 1) = 1 := by simp [h1]
  have e2 : dualSize (fun _ => 1) ≤ 0 := by
    unfold dualSize
    apply Real.sSup_le _ le_rfl
    rintro a ⟨v, -, -, rfl⟩
    simp
  rw [e1] at hh
  linarith
