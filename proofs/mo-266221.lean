import OMAStatements.S_mo_266221

open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_266221
open scoped NNReal

private lemma gaussian_interval_pos {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < gaussianReal 0 v (Ioo a b) := by
  by_contra! h
  have hz : gaussianReal 0 v (Ioo a b) = 0 := le_antisymm h bot_le
  have hvol := gaussianReal_absolutelyContinuous' 0 hv hz
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol
  exact (not_le_of_gt (sub_pos.mpr hab)) hvol

theorem OMA.solution : type_of% @OMA.S_mo_266221.main := by
  constructor
  · intro i
    cases i
    · rfl
    · have hfst : sample.map Prod.fst = gaussianReal 0 1 := by simp [sample]
      have hsnd : sample.map Prod.snd = gaussianReal 0 3 := by simp [sample]
      have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) sample :=
        indepFun_prod (X := id) (Y := id) measurable_id measurable_id
      have hsum : sample.map (fun z : ℝ × ℝ => z.1 + z.2) = gaussianReal 0 4 := by
        change sample.map (Prod.fst + Prod.snd) = gaussianReal 0 4
        simpa only [zero_add, show (1 : ℝ≥0) + 3 = 4 by norm_num] using
          gaussianReal_add_gaussianReal_of_indepFun hind hfst hsnd
      have hmul : sample.map (fun z : ℝ × ℝ => 2 * z.1) = gaussianReal 0 4 := by
        change sample.map ((fun x : ℝ => 2 * x) ∘ Prod.fst) = gaussianReal 0 4
        rw [← Measure.map_map (f := Prod.fst) (g := fun x : ℝ => 2 * x)
          (by fun_prop) measurable_fst, hfst, gaussianReal_map_const_mul, mul_zero]
        congr 1
        apply NNReal.coe_injective
        norm_num
      change sample.map (Real.exp ∘ fun z : ℝ × ℝ => 2 * z.1) =
        sample.map (Real.exp ∘ fun z : ℝ × ℝ => z.1 + z.2)
      rw [← Measure.map_map Real.measurable_exp (by fun_prop), hmul,
        ← Measure.map_map Real.measurable_exp (by fun_prop), hsum]
  · let h : C(ℝ, ℝ) := ⟨fun x => max 0 (min 1 (x - 1)), by fun_prop⟩
    have hb (x : ℝ) : 0 ≤ h x ∧ h x ≤ 1 :=
      ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hz (x : ℝ) : h x = 0 ↔ x ≤ 1 := by
      change max 0 (min 1 (x - 1)) = 0 ↔ x ≤ 1
      rw [max_eq_left_iff, min_le_iff, sub_nonpos]
      norm_num
    refine ⟨h, hb, ?_⟩
    have hzero (x y : ℝ) : h (Real.exp x) + h (Real.exp y) = 0 ↔ x ≤ 0 ∧ y ≤ 0 := by
      rw [add_eq_zero_iff_of_nonneg (hb _).1 (hb _).1, hz, hz,
        Real.exp_le_one_iff, Real.exp_le_one_iff]
    let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Iic 0
    let B : Set (ℝ × ℝ) := A ∩ (fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Iic 0
    have hmB : MeasurableSet B :=
      (measurable_fst measurableSet_Iic).inter
        ((measurable_fst.add measurable_snd) measurableSet_Iic)
    have hA : (fun z => h (coupled false z) + h (coupled true z)) ⁻¹' {0} = A := by
      ext z
      change h (Real.exp z.1) + h (Real.exp (2 * z.1)) = 0 ↔ z.1 ≤ 0
      rw [hzero]
      exact ⟨And.left, fun hx => ⟨hx, by linarith⟩⟩
    have hB : (fun z => h (monitored false z) + h (monitored true z)) ⁻¹' {0} = B := by
      ext z
      exact hzero z.1 (z.1 + z.2)
    have hpos : 0 < sample (A \ B) := by
      have hrect : Ioo (-1 : ℝ) 0 ×ˢ Ioo (1 : ℝ) 2 ⊆ A \ B := by
        intro z hz
        have hx : -1 < z.1 ∧ z.1 < 0 := hz.1
        have hy : 1 < z.2 ∧ z.2 < 2 := hz.2
        refine ⟨hx.2.le, ?_⟩
        intro hzB
        have hs : z.1 + z.2 ≤ 0 := hzB.2
        linarith [hx.1, hy.1]
      refine lt_of_lt_of_le ?_ (measure_mono hrect)
      rw [sample, Measure.prod_prod]
      exact ENNReal.mul_pos_iff.mpr ⟨gaussian_interval_pos (by norm_num) (by norm_num),
        gaussian_interval_pos (by norm_num) (by norm_num)⟩
    intro heq
    have heq0 := congrArg (fun μ : Measure ℝ => μ {0}) heq
    have hmc : Measurable (fun z => h (coupled false z) + h (coupled true z)) := by
      change Measurable (fun z : ℝ × ℝ => h (Real.exp z.1) + h (Real.exp (2 * z.1)))
      exact (h.continuous.measurable.comp (by fun_prop)).add
        (h.continuous.measurable.comp (by fun_prop))
    have hmm : Measurable (fun z => h (monitored false z) + h (monitored true z)) := by
      change Measurable (fun z : ℝ × ℝ => h (Real.exp z.1) + h (Real.exp (z.1 + z.2)))
      exact (h.continuous.measurable.comp (by fun_prop)).add
        (h.continuous.measurable.comp (by fun_prop))
    change (sample.map _ : Measure ℝ) {0} = (sample.map _ : Measure ℝ) {0} at heq0
    rw [Measure.map_apply hmc (measurableSet_singleton 0),
      Measure.map_apply hmm (measurableSet_singleton 0), hA, hB] at heq0
    have hfin : sample B ≠ ⊤ := by unfold sample; exact measure_ne_top _ _
    rw [measure_sdiff inter_subset_left hmB.nullMeasurableSet hfin,
      heq0, tsub_self] at hpos
    exact (lt_irrefl 0) hpos
