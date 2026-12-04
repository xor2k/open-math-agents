import OMAStatements.S_mo_324135
open OMA.S_mo_324135

lemma omega_a_apply_mo324135 (y : V) : omega a y = y 1 := by
  change 1 * y 1 - 0 * y 0 + 0 * y 3 - 0 * y 2 = y 1
  ring

lemma vector_four_two_mo324135 (w x y z : ℝ) : (![w, x, y, z] : V) 2 = y := rfl

lemma vector_four_three_mo324135 (w x y z : ℝ) : (![w, x, y, z] : V) 3 = z := rfl

theorem OMA.solution : type_of% @OMA.S_mo_324135.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [omega, a, f, vector_four_two_mo324135, vector_four_three_mo324135]
  · norm_num [omega, b, g, vector_four_two_mo324135, vector_four_three_mo324135]
  · intro x hxA hxB
    funext i
    fin_cases i
    · exact hxB.1.trans hxA.1
    · exact hxB.2
    · exact hxA.1
    · exact hxA.2
  · intro x
    refine ⟨x 0 - x 2, x 1, x 2, x 3, ?_⟩
    funext i
    fin_cases i <;> norm_num [a, f, b, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> first | rfl | ring
  · norm_num [volume, omega, a, f, b, g, vector_four_two_mo324135, vector_four_three_mo324135]
  · rintro ⟨J, ⟨hSquare, hPreserve, hPositive⟩, hA, hB⟩
    have hJa : A (J a) := hA a ⟨rfl, rfl⟩
    have hJb : B (J b) := hB b ⟨rfl, rfl⟩
    have ha : a ≠ 0 := by
      intro he
      have hc := congrFun he (0 : Fin 4)
      change (1 : ℝ) = 0 at hc
      exact one_ne_zero hc
    have hpos := hPositive a ha
    rw [omega_a_apply_mo324135] at hpos
    have hz := hPreserve a (J b)
    rw [hSquare b, omega_a_apply_mo324135, hJb.2] at hz
    change (J a) 0 * (-(0 : ℝ)) - (J a) 1 * (-(1 : ℝ)) +
      (J a) 2 * (-(0 : ℝ)) - (J a) 3 * (-(1 : ℝ)) = 0 at hz
    rw [hJa.2] at hz
    linarith
