import OMAStatements.S_mo_357167

theorem OMA.solution : type_of% @OMA.S_mo_357167.main := by
  intro R _ d A hd hA
  dsimp only
  have curvature (x : R) :
      d (d x + A * x) + A * (d x + A * x) = (d A + A * A) * x := by
    rw [map_add, hd, zero_add, hA, mul_add, add_mul, mul_assoc]
    rw [← add_assoc, sub_add_cancel]
  refine ⟨curvature, ?_⟩
  constructor
  · intro h
    simpa only [mul_one] using (curvature 1).symm.trans (h 1)
  · intro h x
    rw [curvature, h, zero_mul]
