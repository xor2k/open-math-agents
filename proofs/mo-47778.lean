import OMAStatements.S_mo_47778

/-- With `u ≡ 1`, the ratio `u (f (x, y)) / u x` is constantly one, so `Ψ ≡ 1`
works with the second projection as `w`. -/
theorem OMA.solution : type_of% @OMA.S_mo_47778.main := by
  intro f _
  refine ⟨fun _ => 1, Prod.snd, fun _ => 1,
    contDiff_const, contDiff_snd, contDiff_const, ?_, ?_, ?_⟩
  · intro x y
    exact (one_mul (1 : ℝ)).symm
  · intro x
    simp
  · intro x y
    simp [deriv_id'']
