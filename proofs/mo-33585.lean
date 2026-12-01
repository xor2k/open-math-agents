import OMAStatements.S_mo_33585

/-- Pull back the homogeneous Hom spaces along reduction modulo two, as in the
change-of-grading construction of Polishchuk and Positselski (§2.5, arXiv:1010.0982). -/
theorem OMA.solution : type_of% @OMA.S_mo_33585.main := by
  intro k _ O H _ _ T A
  refine ⟨{
    piece := fun a b n => A.piece a b (n : ZMod 2)
    unit_mem := ?_
    mul_mem := ?_
    d_mem := ?_
    leib := ?_ }, fun _ _ _ => rfl⟩
  · intro a
    simpa only [Int.cast_zero] using A.unit_mem a
  · intro a b c i j y x hy hx
    simpa only [Int.cast_add] using A.mul_mem hy hx
  · intro a b i x hx
    simpa only [Int.cast_add, Int.cast_one] using A.d_mem hx
  · intro a b c i y x hy
    exact A.leib x hy
