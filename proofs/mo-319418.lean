import OMAStatements.S_mo_319418

open OMA.S_mo_319418

local instance (p : ℤ × ℤ) : Decidable (InGrid 6 p) := by
  unfold InGrid
  infer_instance

local instance (p q r : ℤ × ℤ) : Decidable (Collinear3 p q r) := by
  unfold Collinear3
  infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_319418.main := by
  refine ⟨{(0, 0), (0, 1), (1, 1), (1, 3), (2, 0),
           (3, 5), (4, 2), (4, 3), (5, 2), (5, 4)}, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel
