import OMAStatements.S_wp_characterize_all_algebraic_number_fields_that_have_some_power_basis

theorem OMA.solution : type_of% @OMA.S_wp_characterize_all_algebraic_number_fields_that_have_some_power_basis.main := by
  intro n hn
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have : NeZero (n : ℚ) := ⟨by exact_mod_cast Nat.ne_of_gt hn⟩
  let K := CyclotomicField n ℚ
  have : IsCyclotomicExtension {n} ℚ K :=
    CyclotomicField.isCyclotomicExtension n ℚ
  have hζ := IsCyclotomicExtension.zeta_spec n ℚ K
  let pb := (Algebra.adjoin.powerBasis' (hζ.isIntegral hn)).map hζ.adjoinEquivRingOfIntegers
  refine ⟨pb, ?_, ?_⟩
  · have hgen : (pb.gen : K) = IsCyclotomicExtension.zeta n ℚ K := by
      dsimp only [pb]
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, PowerBasis.map_gen,
        Algebra.adjoin.powerBasis'_gen]
      simp only [IsPrimitiveRoot.adjoinEquivRingOfIntegers_apply, IsIntegralClosure.algebraMap_lift]
      rfl
    rwa [hgen]
  · exact pb.finrank.symm.trans
      ((NumberField.RingOfIntegers.rank K).trans (IsCyclotomicExtension.Rat.finrank n K))
