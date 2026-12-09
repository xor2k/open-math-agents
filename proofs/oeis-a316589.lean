import OMAStatements.S_oeis_a316589
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a316589.main := by
  refine ⟨by norm_num, by decide, by norm_num, ?_, by decide, by decide, by norm_num, by norm_num, by norm_num, by decide⟩
  decide +kernel
