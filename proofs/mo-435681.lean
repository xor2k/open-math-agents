import OMAStatements.S_mo_435681

open OMA.S_mo_435681

theorem OMA.solution : type_of% @OMA.S_mo_435681.main := by
  intro G _ H r hr hr₁ c
  dsimp only
  let o : G ⧸ H := ((1 : G) : G ⧸ H)
  -- adapted from `smul_oo` in mo-157586.lean
  have fixes (h : H) : (h : G) • o = o := by
    dsimp only [o]
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
    simp
  refine ⟨?_, ?_, ?_⟩
  · intro g h x
    dsimp only
    have factor_mul : factor r hr (g * h) x = factor r hr g (h • x) * factor r hr h x := by
      apply Subtype.ext
      change (r ((g * h) • x))⁻¹ * (g * h * r x) =
        ((r (g • (h • x)))⁻¹ * (g * r (h • x))) * ((r (h • x))⁻¹ * (h * r x))
      rw [mul_smul]
      group
    rw [factor_mul, map_mul]
    rfl
  · intro h
    have factor_at_base : factor r hr (h : G) o = h := by
      apply Subtype.ext
      change (r ((h : G) • o))⁻¹ * ((h : G) * r o) = (h : G)
      rw [fixes, hr₁, inv_one, one_mul, mul_one]
    change (c (factor r hr (h : G) o)).toAdd = (c h).toAdd
    rw [factor_at_base]
  · intro F hF hFc
    refine ⟨fun x => F (r x) o, ?_⟩
    intro g x
    dsimp only
    have section_smul (y : G ⧸ H) : r y • o = y := by
      dsimp only [o]
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, hr]
    have recombine : r (g • x) * (factor r hr g x : G) = g * r x := by
      change r (g • x) * ((r (g • x))⁻¹ * (g * r x)) = g * r x
      exact mul_inv_cancel_left _ _
    -- Evaluate the cocycle on the two factorizations of `g * r x` at the identity coset.
    have hleft := hF g (r x) o
    rw [section_smul] at hleft
    have hright := hF (r (g • x)) (factor r hr g x : G) o
    rw [recombine, fixes, hFc] at hright
    omega
