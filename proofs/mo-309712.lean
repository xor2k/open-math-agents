import OMAStatements.S_mo_309712

open OMA.S_mo_309712

private abbrev maxSemiring (G : Type*) [LinearOrderedCommGroupWithZero G] : CommSemiring G where
  __ := (inferInstance : CommMonoidWithZero G)
  add := max
  add_assoc := max_assoc
  add_comm := max_comm
  zero_add _ := max_eq_right zero_le
  add_zero _ := max_eq_left zero_le
  nsmul := @nsmulRec G ⟨0⟩ ⟨max⟩
  left_distrib a _ _ := (monotone_mul_left_of_nonneg (a := a) zero_le).map_max
  right_distrib _ _ c := (monotone_mul_right_of_nonneg (a := c) zero_le).map_max

private theorem maxSemiring_ordered (G : Type*) [LinearOrderedCommGroupWithZero G] :
    @IsOrderedRing G (maxSemiring G).toSemiring _ := by
  let _ : Semiring G := (maxSemiring G).toSemiring
  exact
    { add_le_add_left := fun _ _ hab _ => max_le_max hab le_rfl
      add_le_add_right := fun _ _ hab _ => max_le_max le_rfl hab
      zero_le_one := zero_le
      mul_le_mul_of_nonneg_left := fun _ ha _ _ hbc => mul_le_mul_of_nonneg_left hbc ha
      mul_le_mul_of_nonneg_right := fun _ ha _ _ hbc => mul_le_mul_of_nonneg_right hbc ha }

theorem OMA.solution : type_of% @OMA.S_mo_309712.main := by
  constructor
  · intro R _ v
    constructor
    · rintro ⟨hone, hmul, hzero, hadd⟩
      let a : AbsoluteValue R NNReal :=
        { toFun := v
          map_mul' := hmul
          nonneg' := fun _ => zero_le
          eq_zero' := hzero
          add_le' := hadd }
      exact ⟨a, hone, fun _ => rfl⟩
    · rintro ⟨a, hone, ha⟩
      rw [← funext ha]
      exact ⟨hone, a.map_mul, fun _ => a.eq_zero, a.add_le⟩
  · intro G _
    refine ⟨maxSemiring G, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl,
      maxSemiring_ordered G, ?_⟩
    intro R _ v
    have valuation_iff : @IsSemival R G _ (maxSemiring G) _ v ↔
        ∃ a : Valuation R G, (∀ x, a x = v x) ∧ ∀ x, a x = 0 ↔ x = 0 := by
      constructor
      · rintro ⟨hone, hmul, hzero, hadd⟩
        let a : Valuation R G :=
          { toFun := v
            map_one' := hone
            map_mul' := hmul
            map_zero' := (hzero 0).2 rfl
            map_add_le_max' := hadd }
        exact ⟨a, fun _ => rfl, hzero⟩
      · rintro ⟨a, ha, hzero⟩
        rw [← funext ha]
        exact ⟨a.map_one, a.map_mul, hzero, a.map_add⟩
    refine ⟨valuation_iff, ?_⟩
    intro hv x y hne
    obtain ⟨a, ha, _⟩ := valuation_iff.mp hv
    rw [← funext ha] at hne ⊢
    exact a.map_add_of_distinct_val hne
