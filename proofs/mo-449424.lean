import OMAStatements.S_mo_449424

open OMA.S_mo_449424

theorem OMA.solution : type_of% @OMA.S_mo_449424.main := by
  intro X Y _ _
  refine ⟨?_, ?_, ?_⟩
  · intro x y x' y'
    unfold crossRatio
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_comm (dist x x'), mul_comm (dist x y')]
    · rw [dist_comm x x', dist_comm y y', dist_comm x y', dist_comm y x',
        mul_comm (dist y' x)]
    · rw [inv_div]
  · intro x y x' y' z' hx hy
    unfold crossRatio
    rw [div_mul_div_comm]
    have h := mul_ne_zero (dist_ne_zero.mpr hx) (dist_ne_zero.mpr hy)
    exact (congrArg₂ (fun a b : ℝ => a / b)
      (show dist x x' * dist y y' * (dist x y' * dist y z') =
        dist x y' * dist y y' * (dist x x' * dist y z') by ac_rfl)
      (show dist x y' * dist y x' * (dist x z' * dist y y') =
        dist x y' * dist y y' * (dist x z' * dist y x') by ac_rfl)).trans
      (mul_div_mul_left _ _ h)
  · intro f c hc hf x y x' y'
    unfold crossRatio
    rw [hf, hf, hf, hf, mul_mul_mul_comm c _ c, mul_mul_mul_comm c (dist x y') c,
      mul_div_mul_left _ _ (mul_ne_zero hc.ne' hc.ne')]
