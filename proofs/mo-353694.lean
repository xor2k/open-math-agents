import OMAStatements.S_mo_353694

/-
The two decompositions noted by Benjamin Steinberg in MathOverflow question 353694
provide finite supports whose union yields a two-sided local unit.
-/
theorem OMA.solution : type_of% @OMA.S_mo_353694.main := by
  classical
  intro A ι _ e hPrimitive hOrthogonal
  have idem (i : ι) : e i * e i = e i := (hPrimitive i).1
  constructor
  · intro ⟨hRight, hLeft⟩ a
    obtain ⟨s, f, hf, hs⟩ := hRight.1 a
    obtain ⟨t, g, hg, ht⟩ := hLeft.1 a
    let u := s ∪ t
    have mul_unit (i : ι) (hi : i ∈ u) : e i * (∑ j ∈ u, e j) = e i := by
      rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
      · exact idem i
      · intro j _ hji
        exact hOrthogonal i j hji.symm
    have unit_mul (i : ι) (hi : i ∈ u) : (∑ j ∈ u, e j) * e i = e i := by
      rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
      · exact idem i
      · intro j _ hji
        exact hOrthogonal j i hji
    refine ⟨u, ?_, ?_⟩
    · rw [← ht, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨x, hx⟩ := hg i hi
      rw [hx, ← mul_assoc, unit_mul i (Finset.mem_union.mpr (Or.inr hi))]
    · rw [← hs, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨x, hx⟩ := hf i hi
      rw [hx, mul_assoc, mul_unit i (Finset.mem_union.mpr (Or.inl hi))]
  · intro hUnit
    constructor
    · constructor
      · intro a
        obtain ⟨s, _, hs⟩ := hUnit a
        exact ⟨s, fun i => a * e i, fun _ _ => ⟨a, rfl⟩,
          (Finset.mul_sum s e a).symm.trans hs⟩
      · intro s f hf hzero i hi
        calc
          f i = f i * e i := by
            obtain ⟨x, hx⟩ := hf i hi
            rw [hx, mul_assoc, idem i]
          _ = ∑ j ∈ s, f j * e i := by
            symm
            apply Finset.sum_eq_single_of_mem i hi
            intro j hj hji
            obtain ⟨x, hx⟩ := hf j hj
            rw [hx, mul_assoc, hOrthogonal j i hji, mul_zero]
          _ = 0 := by rw [← Finset.sum_mul, hzero, zero_mul]
    · constructor
      · intro a
        obtain ⟨s, hs, _⟩ := hUnit a
        exact ⟨s, fun i => e i * a, fun _ _ => ⟨a, rfl⟩,
          (Finset.sum_mul s e a).symm.trans hs⟩
      · intro s f hf hzero i hi
        calc
          f i = e i * f i := by
            obtain ⟨x, hx⟩ := hf i hi
            rw [hx, ← mul_assoc, idem i]
          _ = ∑ j ∈ s, e i * f j := by
            symm
            apply Finset.sum_eq_single_of_mem i hi
            intro j hj hji
            obtain ⟨x, hx⟩ := hf j hj
            rw [hx, ← mul_assoc, hOrthogonal i j hji.symm, zero_mul]
          _ = 0 := by rw [← Finset.mul_sum, hzero, mul_zero]
