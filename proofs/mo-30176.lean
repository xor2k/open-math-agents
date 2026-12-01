import OMAStatements.S_mo_30176

/-- The finite-dimensional obstruction discussed by Theo Johnson-Freyd in
https://mathoverflow.net/questions/25020 already occurs for the abelian Lie algebra `ℚ`.
Its universal generator would satisfy a monic polynomial vanishing at every rational. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_30176.main) := by
  intro h
  let rationalLieRing : LieRing ℚ := LieRing.ofAssociativeRing
  have bracket_eq_zero (x y : ℚ) : ⁅x, y⁆ = 0 := by
    rw [LieRing.of_associative_ring_bracket, mul_comm x y, sub_self]
  have symmetric (x y : ℚ) : LinearMap.mul ℚ ℚ x y = LinearMap.mul ℚ ℚ y x :=
    mul_comm x y
  have nondegenerate (x : ℚ) (hx : ∀ y, LinearMap.mul ℚ ℚ x y = 0) : x = 0 := by
    simpa only [LinearMap.mul_apply', mul_one] using hx 1
  have invariant (x y z : ℚ) :
      LinearMap.mul ℚ ℚ ⁅x, y⁆ z = LinearMap.mul ℚ ℚ x ⁅y, z⁆ := by
    simp only [bracket_eq_zero, LinearMap.mul_apply', zero_mul, mul_zero]
  obtain ⟨U, _, _, _, i, _, lift⟩ := h ℚ (LinearMap.mul ℚ ℚ) symmetric nondegenerate invariant
  obtain ⟨p, hp, hp_at_i⟩ := IsIntegral.of_finite ℚ (i 1)
  rw [← Polynomial.aeval_def] at hp_at_i
  have root (a : ℚ) : p.IsRoot a := by
    have preserves_bracket (x y : ℚ) :
        LinearMap.mul ℚ ℚ a ⁅x, y⁆ =
          LinearMap.mul ℚ ℚ a x * LinearMap.mul ℚ ℚ a y -
            LinearMap.mul ℚ ℚ a y * LinearMap.mul ℚ ℚ a x := by
      rw [bracket_eq_zero, map_zero, sub_eq_zero.mpr (mul_comm _ _)]
    obtain ⟨g, hg, _⟩ := lift ℚ (LinearMap.mul ℚ ℚ a) preserves_bracket
    have hg_one : g (i 1) = a := by
      simpa only [LinearMap.mul_apply', mul_one] using hg 1
    have ha : Polynomial.aeval a p = 0 := by
      rw [← hg_one, Polynomial.aeval_algHom_apply, hp_at_i, map_zero]
    simpa only [Polynomial.IsRoot.def, Polynomial.coe_aeval_eq_eval] using ha
  have roots_univ : {a : ℚ | p.IsRoot a} = Set.univ := Set.eq_univ_of_forall root
  exact hp.ne_zero (Polynomial.eq_zero_of_infinite_isRoot p (roots_univ ▸ Set.infinite_univ))
