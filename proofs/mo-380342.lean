import OMAStatements.S_mo_380342

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_380342.main := by
  intro L r hr h2r
  have hset : {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x - L| < r} =
      Set.Ioo 0 r ∪ Set.Ioo (L - r) L := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_union, min_lt_iff]
    constructor
    · rintro ⟨⟨hx0, hxL⟩, hlt | hlt⟩
      · left
        refine ⟨hx0, ?_⟩
        rw [abs_of_pos hx0] at hlt
        exact hlt
      · right
        refine ⟨?_, hxL⟩
        rw [abs_of_neg (sub_neg.mpr hxL), neg_sub] at hlt
        linarith
    · rintro (⟨hx0, hxr⟩ | ⟨hxLr, hxL⟩)
      · refine ⟨⟨hx0, by linarith⟩, Or.inl ?_⟩
        rw [abs_of_pos hx0]
        exact hxr
      · refine ⟨⟨by linarith, hxL⟩, Or.inr ?_⟩
        rw [abs_of_neg (sub_neg.mpr hxL), neg_sub]
        linarith
  have hdisj : Disjoint (Set.Ioo 0 r) (Set.Ioo (L - r) L) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_Ioo] at hx1 hx2
    linarith
  rw [hset, measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo]
  rw [sub_zero, sub_sub_cancel]
  rw [← ENNReal.ofReal_add hr hr, two_mul]
