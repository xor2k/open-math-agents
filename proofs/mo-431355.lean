import OMAStatements.S_mo_431355

theorem OMA.solution : type_of% @OMA.S_mo_431355.main := by
  intro nodes ω hω f hf target
  let w : ℂ := Complex.I * (ω : ℂ)
  -- The nodal polynomial vanishes at the real samples and is nonzero at w.
  let p := Lagrange.nodal nodes Complex.ofReal
  have hp : p.eval w ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro x _ h
    exact hω (by simpa [w, Complex.I_mul_im] using congrArg Complex.im h)
  let c := (target - f w) / p.eval w
  refine ⟨fun z => f z + c * p.eval z, ?_, ?_, ?_⟩
  · exact hf.add (p.differentiable.const_mul c)
  · intro x hx
    change f (x : ℂ) + c * p.eval (x : ℂ) = f (x : ℂ)
    have hpx : p.eval (x : ℂ) = 0 := Lagrange.eval_nodal_at_node hx
    rw [hpx, mul_zero, add_zero]
  · change f w + (target - f w) / p.eval w * p.eval w = target
    rw [div_mul_cancel₀ _ hp, add_sub_cancel]
