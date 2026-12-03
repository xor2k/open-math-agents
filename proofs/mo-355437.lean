import OMAStatements.S_mo_355437

open OMA.S_mo_355437
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_355437.main := by
  intro Ω inst μ X m h n hh hn
  have hn_pos : 0 < n := hh.trans hn
  constructor
  · exact mul_neg_of_pos_of_neg hh
      (Real.log_neg (div_pos hh hn_pos) ((div_lt_one hn_pos).2 hn))
  · exact integral_nonneg (fun ω => sq_nonneg (X ω - m))
