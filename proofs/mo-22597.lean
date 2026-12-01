import OMAStatements.S_mo_22597

open OMA.S_mo_22597

-- Following Peter Samuelson's reduction, compare an algebra with its own twist.
theorem OMA.solution : type_of% @OMA.S_mo_22597.main := by
  let : LieRing ℚ := LieRing.ofAssociativeRing
  let g : TwoTermDGLA ℚ ℚ :=
    { act := LinearMap.mul ℚ ℚ
      d := 0
      rep := by
        intro a b x
        simp [LieRing.of_associative_ring_bracket, mul_comm a b, ← mul_assoc]
      deriv := by simp }
  have differential (p a : ℚ) : twistedD g p a = -(a * p) := by
    simp [twistedD, g, mul_comm]
  refine ⟨ℚ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance, g, 1,
    one_ne_zero, ?_, ?_⟩
  · intro h
    have h₁ := DFunLike.congr_fun h (1 : ℚ)
    simp [differential] at h₁
  · refine ⟨fun e => ?_⟩
    let x : LinearMap.ker (twistedD g 0) :=
      ⟨1, by simp [LinearMap.mem_ker, differential]⟩
    have hx : e x = 0 := by
      apply Subtype.ext
      have hm := LinearMap.mem_ker.mp (e x).property
      simpa [differential] using hm
    have hzero : x = 0 := e.injective (hx.trans e.map_zero.symm)
    exact one_ne_zero (congrArg Subtype.val hzero)
