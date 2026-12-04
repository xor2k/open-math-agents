import OMAStatements.S_mo_334453

open OMA.S_mo_334453

theorem OMA.solution : type_of% @OMA.S_mo_334453.main := by
  intro Tile across
  rintro ⟨v, hv, h⟩
  have n01 : (0 : Fin 4) ≠ 1 := by decide
  have n02 : (0 : Fin 4) ≠ 2 := by decide
  have n03 : (0 : Fin 4) ≠ 3 := by decide
  have n12 : (1 : Fin 4) ≠ 2 := by decide
  have n13 : (1 : Fin 4) ≠ 3 := by decide
  have n23 : (2 : Fin 4) ≠ 3 := by decide
  have h01 := h 0 1 n01
  have h02 := h 0 2 n02
  have h03 := h 0 3 n03
  have h12 := h 1 2 n12
  have h13 := h 1 3 n13
  have h23 := h 2 3 n23
  have d01 : v 0 ≠ v 1 := fun e => n01 (hv e)
  have d02 : v 0 ≠ v 2 := fun e => n02 (hv e)
  have d03 : v 0 ≠ v 3 := fun e => n03 (hv e)
  have d12 : v 1 ≠ v 2 := fun e => n12 (hv e)
  have d13 : v 1 ≠ v 3 := fun e => n13 (hv e)
  have d23 : v 2 ≠ v 3 := fun e => n23 (hv e)
  clear h hv
  grind
