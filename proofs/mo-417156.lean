import OMAStatements.S_mo_417156

open OMA.S_mo_417156

theorem OMA.solution : type_of% @OMA.S_mo_417156.main := by
  intro x y t dx dy hx hy hpos
  dsimp only
  have hsum : HasDerivAt (fun s => (x s)^2 + (y s)^2)
      (2 * x t * dx + 2 * y t * dy) t := by
    convert (hx.pow 2).add (hy.pow 2) using 1 <;> first | rfl | norm_num
  have hr : HasDerivAt (fun s => Real.sqrt ((x s)^2 + (y s)^2))
      ((2 * x t * dx + 2 * y t * dy) /
        (2 * Real.sqrt ((x t)^2 + (y t)^2))) t :=
    hsum.sqrt hpos.ne'
  have hr0 : Real.sqrt ((x t)^2 + (y t)^2) ≠ 0 :=
    (Real.sqrt_pos.2 hpos).ne'
  refine ⟨hx.div hr hr0, hy.div hr hr0, ?_⟩
  rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']
