import OMAStatements.S_mo_408968

open Set MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_408968

private theorem piece_subset {C : Set Plane} {n : ℕ} {P : Fin n → Set Plane}
    (hP : partition C P) (i : Fin n) : P i ⊆ C :=
  hP.2.2 ▸ subset_iUnion P i

private theorem sum_area {C : Set Plane} {n : ℕ} {P : Fin n → Set Plane}
    (hC : Bornology.IsBounded C) (hP : partition C P) : ∑ i, area (P i) = area C := by
  have hfin (i : Fin n) : volume (P i) ≠ ⊤ :=
    (hC.subset (piece_subset hP i)).measure_lt_top.ne
  rw [← hP.2.2]
  simp only [area, Measure.real, measure_iUnion₀ hP.2.1
    (fun i => (hP.1 i).2.nullMeasurableSet), tsum_fintype, ENNReal.toReal_sum (fun i _ => hfin i)]

private theorem rectangle_area {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    area (Ioc a b ×ˢ Ioc c d) = (b - a) * (d - c) := by
  rw [area, Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Ioc_of_le hab, Real.volume_real_Ioc_of_le hcd]

private theorem capped_example :
    ∃ (C : Set Plane) (P : Fin 2 → Set Plane), Convex ℝ C ∧ partition C P ∧
      (∀ Q : Fin 2 → Set Plane, partition C Q →
        max (cappedArea (P 0)) (cappedArea (P 1)) ≤
          max (cappedArea (Q 0)) (cappedArea (Q 1))) ∧
      cappedArea (P 0) ≠ cappedArea (P 1) := by
  let C : Set Plane := Ioc 0 3 ×ˢ Ioc 0 1
  let L : Set Plane := Ioc 0 (1 / 2) ×ˢ Ioc 0 1
  let R : Set Plane := Ioc (1 / 2) 3 ×ˢ Ioc 0 1
  let P : Fin 2 → Set Plane := Fin.cons L (fun _ : Fin 1 => R)
  have hC : Bornology.IsBounded C := (Metric.isBounded_Ioc _ _).prod (Metric.isBounded_Ioc _ _)
  have hareaC : area C = 3 := by
    dsimp [C]
    rw [rectangle_area (by norm_num) (by norm_num)]
    norm_num
  have hLR : Disjoint L R :=
    disjoint_prod.mpr (Or.inl (Ioc_disjoint_Ioc_of_le le_rfl))
  have hpart : partition C P := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      exact ⟨⟨(convex_Ioc _ _).prod (convex_Ioc _ _), measurableSet_Ioc.prod measurableSet_Ioc⟩,
        ⟨(convex_Ioc _ _).prod (convex_Ioc _ _), measurableSet_Ioc.prod measurableSet_Ioc⟩⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hLR.aedisjoint
      · exact hLR.symm.aedisjoint
      · exact (hij rfl).elim
    · simp only [P, iUnion_cons, iUnion_const, L, R, C, ← union_prod]
      rw [Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]
  have hL : cappedArea (P 0) = 1 / 2 := by
    change min (area L) 1 = _
    dsimp [L]
    rw [rectangle_area (by norm_num) (by norm_num)]
    norm_num
  have hR : cappedArea (P 1) = 1 := by
    change min (area R) 1 = _
    dsimp [R]
    rw [rectangle_area (by norm_num) (by norm_num)]
    norm_num
  refine ⟨C, P, (convex_Ioc _ _).prod (convex_Ioc _ _), hpart, ?_, ?_⟩
  · intro Q hQ
    have hsum := sum_area hC hQ
    rw [Fin.sum_univ_two, hareaC] at hsum
    rw [hL, hR, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    by_cases h : 1 ≤ area (Q 0)
    · exact (show 1 ≤ cappedArea (Q 0) from le_min h le_rfl).trans (le_max_left _ _)
    · exact (show 1 ≤ cappedArea (Q 1) from le_min (by linarith) le_rfl).trans (le_max_right _ _)
  · rw [hL, hR]
    norm_num

private def verticalSlice (C : Set Plane) (s : Set ℝ) : Set Plane :=
  C ∩ Prod.fst ⁻¹' s

private theorem slice_measurable {C : Set Plane} {s : Set ℝ}
    (hC : MeasurableSet C) (hs : MeasurableSet s) : MeasurableSet (verticalSlice C s) :=
  hC.inter (measurable_fst hs)

private theorem slice_convex {C : Set Plane} {s : Set ℝ}
    (hC : Convex ℝ C) (hs : Convex ℝ s) : Convex ℝ (verticalSlice C s) :=
  hC.inter (hs.linear_preimage (LinearMap.fst ℝ ℝ ℝ))

private theorem slice_area_sub {C : Set Plane} (hC : MeasurableSet C) (hB : Bornology.IsBounded C)
    {a b : ℝ} (hab : a ≤ b) :
    area (verticalSlice C (Ioc a b)) =
      area (verticalSlice C (Iic b)) - area (verticalSlice C (Iic a)) := by
  have heq : verticalSlice C (Ioc a b) = verticalSlice C (Iic b) \ verticalSlice C (Iic a) := by
    ext x
    simp only [verticalSlice, mem_inter_iff, mem_preimage, mem_Ioc, mem_Iic,
      mem_sdiff, not_and, not_le]
    tauto
  rw [heq]
  exact measureReal_sdiff (fun x hx => ⟨hx.1, le_trans hx.2 hab⟩)
    (slice_measurable hC measurableSet_Iic) (hB.subset inter_subset_left).measure_lt_top.ne

private theorem exists_vertical_cut {C : Set Plane} (hC : MeasurableSet C)
    (hB : Bornology.IsBounded C) {a : ℝ} (ha : a ∈ Icc 0 (area C)) :
    ∃ t : ℝ, area (verticalSlice C (Iic t)) = a := by
  obtain ⟨R, hR, hnorm⟩ := hB.exists_pos_norm_le
  have hbox : C ⊆ Ioc (-R - 1) R ×ˢ Ioc (-R - 1) R := by
    intro x hx
    have hfst : |x.1| ≤ R := by
      simpa only [Real.norm_eq_abs] using (norm_fst_le x).trans (hnorm x hx)
    have hsnd : |x.2| ≤ R := by
      simpa only [Real.norm_eq_abs] using (norm_snd_le x).trans (hnorm x hx)
    exact ⟨⟨by linarith [(abs_le.mp hfst).1], (abs_le.mp hfst).2⟩,
      ⟨by linarith [(abs_le.mp hsnd).1], (abs_le.mp hsnd).2⟩⟩
  let F (t : ℝ) := area (verticalSlice C (Iic t))
  have hmono : Monotone F := by
    intro x y hxy
    exact measureReal_mono (fun z hz => ⟨hz.1, le_trans hz.2 hxy⟩)
      (hB.subset inter_subset_left).measure_lt_top.ne
  -- The change in cumulative area is bounded by the area of a strip of fixed height.
  have hcont : Continuous F := by
    apply (LipschitzWith.of_le_add_mul' (2 * R + 1) ?_).continuous
    intro x y
    rcases le_or_gt x y with hxy | hyx
    · exact (hmono hxy).trans (le_add_of_nonneg_right (by positivity))
    · have hstrip : verticalSlice C (Ioc y x) ⊆ Ioc y x ×ˢ Ioc (-R - 1) R :=
        fun z hz => ⟨hz.2, (hbox hz.1).2⟩
      have hbounded : Bornology.IsBounded (Ioc y x ×ˢ Ioc (-R - 1) R) :=
        (Metric.isBounded_Ioc _ _).prod (Metric.isBounded_Ioc _ _)
      have hd : area (verticalSlice C (Ioc y x)) ≤ area (Ioc y x ×ˢ Ioc (-R - 1) R) :=
        measureReal_mono hstrip hbounded.measure_lt_top.ne
      rw [slice_area_sub hC hB hyx.le, rectangle_area hyx.le (by linarith)] at hd
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx.le)]
      change F x - F y ≤ _ at hd
      linarith only [hd]
  have hleft : F (-R - 1) = 0 := by
    have hempty : verticalSlice C (Iic (-R - 1)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (not_lt_of_ge hx.2) (hbox hx.1).1.1
    simp [F, hempty, area]
  have hright : F R = area C := by
    have hfull : verticalSlice C (Iic R) = C :=
      subset_antisymm inter_subset_left fun x hx => ⟨hx, (hbox hx).1.2⟩
    simp [F, hfull]
  have ha' : a ∈ Icc (F (-R - 1)) (F R) := by rwa [hleft, hright]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -R - 1 ≤ R) hcont.continuousOn ha'
  exact ⟨t, ht⟩

private theorem exists_equal_partition (n : ℕ) {C : Set Plane} (hC : Convex ℝ C)
    (hM : MeasurableSet C) (hB : Bornology.IsBounded C) (hA : 0 < area C) (hn : 0 < n) :
    ∃ P : Fin n → Set Plane, partition C P ∧ ∀ i, area (P i) = area C / n := by
  induction n generalizing C with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n
      refine ⟨fun _ : Fin 1 => C,
        ⟨fun _ => ⟨hC, hM⟩, ?_, iUnion_const (ι := Fin 1) C⟩, by simp⟩
      intro i j hij
      exact (hij (Subsingleton.elim (α := Fin 1) i j)).elim
    · let a := area C / (↑(n + 1 : ℕ) : ℝ)
      have ha : 0 < a := div_pos hA (by positivity)
      have hmul : a * ((n : ℝ) + 1) = area C := by
        dsimp [a]
        rw [Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ (by positivity)]
      have hnreal : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn'
      have hlt : a < area C := by
        rw [← hmul]
        nlinarith only [mul_pos ha hnreal]
      obtain ⟨t, ht⟩ := exists_vertical_cut hM hB ⟨ha.le, hlt.le⟩
      let L := verticalSlice C (Iic t)
      let R := verticalSlice C (Ioi t)
      have hL : area L = a := ht
      have hRm : MeasurableSet R := slice_measurable hM measurableSet_Ioi
      have hRb : Bornology.IsBounded R := hB.subset inter_subset_left
      have hLR : Disjoint L R := disjoint_left.mpr fun x hleft hright =>
        (not_lt_of_ge (show x.1 ≤ t from hleft.2)) hright.2
      have hcover : L ∪ R = C := by
        simp only [L, R, verticalSlice, ← inter_union_distrib_left, ← preimage_union,
          Iic_union_Ioi, preimage_univ, inter_univ]
      have hareaR : area R = a * (n : ℝ) := by
        have h := measureReal_union (μ := volume) hLR hRm
          (hB.subset (inter_subset_left : L ⊆ C)).measure_lt_top.ne hRb.measure_lt_top.ne
        change area (L ∪ R) = area L + area R at h
        rw [hcover, hL, ← hmul] at h
        linarith only [h]
      have hRa : area R / n = a := by rw [hareaR, mul_div_cancel_right₀ _ hnreal.ne']
      obtain ⟨Q, hQ, hQa⟩ := ih (slice_convex hC (convex_Ioi _)) hRm hRb
        (hareaR ▸ mul_pos ha hnreal) (Nat.pos_of_ne_zero hn')
      let P : Fin (n + 1) → Set Plane := Fin.cons L Q
      have hP (i : Fin n) : P i.succ = Q i := Fin.cons_succ _ _ _
      refine ⟨P, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact ⟨slice_convex hC (convex_Iic _), slice_measurable hM measurableSet_Iic⟩
        | succ i => rw [hP]; exact hQ.1 i
      · intro i j
        change i ≠ j → AEDisjoint volume (P i) (P j)
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact fun hij => (hij rfl).elim
          | succ j =>
            rw [hP]
            exact fun _ => (hLR.mono_right (piece_subset hQ j)).aedisjoint
        | succ i =>
          rw [hP]
          cases j using Fin.cases with
          | zero => exact fun _ => (hLR.mono_right (piece_subset hQ i)).aedisjoint.symm
          | succ j =>
            rw [hP]
            exact fun hij => hQ.2.1 (fun h => hij (congrArg Fin.succ h))
      · rw [show P = Fin.cons L Q from rfl, iUnion_cons, hQ.2.2, hcover]
      · intro i
        change area (P i) = a
        cases i using Fin.cases with
        | zero => exact hL
        | succ i => rw [hP, hQa, hRa]

end OMA.S_mo_408968

open OMA.S_mo_408968 in
theorem OMA.solution : type_of% @OMA.S_mo_408968.main := by
  refine ⟨capped_example, ?_⟩
  intro C n hC hM hB hA hn
  obtain ⟨Q, hQ, hQa⟩ := exists_equal_partition n hC hM hB hA hn
  refine ⟨⟨Q, hQ, hQa⟩, ?_⟩
  intro P hP hmin
  let a := area C / (n : ℝ)
  have hmul : (n : ℝ) * a = area C := by
    dsimp [a]
    exact mul_div_cancel₀ _ (by positivity)
  have hcenter : (∑ i, (area (P i) - a) ^ 2) =
      (∑ i, squaredArea (P i)) - ∑ i, squaredArea (Q i) := by
    calc
      _ = ∑ i, (squaredArea (P i) - (2 * a) * area (P i) + a ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [squaredArea]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_area hB hP, squaredArea, hQa, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        change (∑ i, area (P i) ^ 2) - 2 * a * area C + (n : ℝ) * a ^ 2 =
          (∑ i, area (P i) ^ 2) - (n : ℝ) * a ^ 2
        rw [← hmul]
        ring
  have hnonneg (i : Fin n) : 0 ≤ (area (P i) - a) ^ 2 := sq_nonneg _
  have hz : (∑ i, (area (P i) - a) ^ 2) = 0 :=
    le_antisymm (hcenter.trans_le (sub_nonpos.mpr (hmin Q hQ)))
      (Finset.sum_nonneg fun i _ => hnonneg i)
  have hEq (i : Fin n) : area (P i) = a := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg i)).mp hz i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  intro i j
  simp only [squaredArea, hEq]
