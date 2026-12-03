import OMAStatements.S_mo_289930

open OMA.S_mo_289930
open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289930.main) := by
  classical
  intro h
  letI : MeasurableSpace Bool := ⊤
  have allMeasurable (s : Set Bool) : MeasurableSet s :=
    MeasurableSpace.measurableSet_top
  have measurableFromBool (f : Bool → ℝ) : Measurable f := by
    intro s _
    exact allMeasurable (f ⁻¹' s)
  let a := ENNReal.ofReal (1 / 4)
  let b := ENNReal.ofReal (3 / 4)
  have ha : 0 < a :=
    ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4)
  have hab : a < b :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 3 / 4)).mpr
      (by norm_num : (1 / 4 : ℝ) < 3 / 4)
  let P : Measure Bool := a • Measure.dirac false + b • Measure.dirac true
  have hP (s : Set Bool) :
      P s = (if false ∈ s then a else 0) + (if true ∈ s then b else 0) := by
    simp only [P, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply' _ (allMeasurable s), Set.indicator_apply, Pi.one_apply, smul_eq_mul]
    by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;> simp [hf, ht]
  letI : IsProbabilityMeasure P := ⟨by
    simp only [hP, Set.mem_univ, if_true]
    change ENNReal.ofReal (1 / 4) + ENNReal.ofReal (3 / 4) = 1
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have hsum : (1 / 4 : ℝ) + 3 / 4 = 1 := by norm_num
    rw [hsum, ENNReal.ofReal_one]⟩
  let X : Bool → ℝ := fun
    | false => 2
    | true => 1
  let Y : Bool → ℝ := fun
    | false => 1
    | true => 2
  have hxf : X false = 2 := rfl
  have hxt : X true = 1 := rfl
  have hyf : Y false = 1 := rfl
  have hyt : Y true = 2 := rfl
  have hXpos (ω : Bool) : 0 < X ω := by
    cases ω <;> norm_num [X]
  have hYpos (ω : Bool) : 0 < Y ω := by
    cases ω <;> norm_num [Y]
  have hdom (x : ℝ) : P {ω | x < X ω} ≤ P {ω | x < Y ω} := by
    simp only [hP, Set.mem_setOf_eq, hxf, hxt, hyf, hyt]
    by_cases h1 : x < 1
    · have h2 : x < 2 := lt_trans h1 (by norm_num)
      simp [h1, h2]
    · by_cases h2 : x < 2
      · simpa only [if_pos h2, if_neg h1, add_zero, zero_add] using hab.le
      · simp [h1, h2]
  have sameAtFalse (f g : Bool → ℝ) (r : ℝ) (hmap : P.map f = P.map g)
      (hgf : g false = r) (hgt : g true ≠ r) : f false = r := by
    have hs : MeasurableSet ({r} : Set ℝ) := measurableSet_singleton r
    have hm : P (f ⁻¹' ({r} : Set ℝ)) = a := calc
      P (f ⁻¹' ({r} : Set ℝ)) = (P.map f) {r} :=
        (Measure.map_apply (measurableFromBool f) hs).symm
      _ = (P.map g) {r} := by rw [hmap]
      _ = P (g ⁻¹' {r}) := Measure.map_apply (measurableFromBool g) hs
      _ = a := by simp [hP, hgf, hgt]
    by_contra hne
    by_cases ht : f true = r
    · have heq : b = a := by
        simpa only [hP, Set.mem_preimage, Set.mem_singleton_iff,
          if_neg hne, if_pos ht, zero_add] using hm
      exact (ne_of_lt hab) heq.symm
    · have heq : 0 = a := by
        simpa only [hP, Set.mem_preimage, Set.mem_singleton_iff,
          if_neg hne, if_neg ht, zero_add] using hm
      exact (ne_of_lt ha) heq
  obtain ⟨N, hN, X', Y', Z, _, _, _, hmapX, hmapY, hZ⟩ :=
    h Bool P X Y (measurableFromBool X) (measurableFromBool Y) hXpos hYpos hdom
  have hxf' : X' false = 2 :=
    sameAtFalse X' X 2 hmapX hxf (by norm_num [hxt])
  have hyf' : Y' false = 1 :=
    sameAtFalse Y' Y 1 hmapY hyf (by norm_num [hyt])
  have hn : false ∉ N := by
    intro hmem
    have hsingle : P ({false} : Set Bool) = a := by simp [hP]
    have hle : P ({false} : Set Bool) ≤ P N :=
      measure_mono (Set.singleton_subset_iff.mpr hmem)
    rw [hsingle, hN] at hle
    exact (not_le_of_gt ha) hle
  obtain ⟨hz, heq⟩ := hZ false hn
  rw [hxf', hyf'] at heq
  linarith only [hz, heq]
