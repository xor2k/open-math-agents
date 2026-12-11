import OMAStatements.S_mo_364845

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace OMA.Mo364845Counterexample

private abbrev Sample := Set.Icc (0 : ℝ) 1

private noncomputable def test (s : Finset Sample) (a : ℝ) : Sample → ℝ :=
  (s : Set Sample).indicator (fun _ => a)

private lemma abs_test_le (s : Finset Sample) (a : ℝ) (x : Sample) :
    |test s a x| ≤ |a| := by
  by_cases hx : x ∈ (s : Set Sample)
  · simp [test, Set.indicator_of_mem hx]
  · simp [test, Set.indicator_of_notMem hx]

private lemma test_bdd (s : Finset Sample) (a : ℝ) :
    BddAbove (range fun x => |test s a x|) := by
  exact ⟨|a|, by rintro _ ⟨x, rfl⟩; exact abs_test_le s a x⟩

private lemma test_ae_zero (s : Finset Sample) (a : ℝ) :
    test s a =ᵐ[(volume : Measure Sample)] 0 := by
  have h : ∀ᵐ x ∂(volume : Measure Sample), x ∉ (s : Set Sample) :=
    compl_mem_ae_iff.mpr (s.measure_zero volume)
  filter_upwards [h] with x hx
  simp [test, Set.indicator_of_notMem hx]

private noncomputable def δ (n : ℕ) : ℝ :=
  if n = 0 then 1 else (Real.sqrt (n : ℝ))⁻¹

private lemma δ_pos (n : ℕ) : 0 < δ n := by
  by_cases hn : n = 0
  · simp [δ, hn]
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    simpa [δ, hn] using inv_pos.mpr (Real.sqrt_pos.mpr hn')

private lemma δ_tendsto : Tendsto δ atTop (𝓝 0) := by
  apply (tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simp [δ, Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)]

end OMA.Mo364845Counterexample

open OMA.Mo364845Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364845.main) := by
  classical
  intro h
  let Q : Measure Sample := volume
  let P : Measure (ℕ → Sample) := Measure.infinitePi (fun _ : ℕ => Q)
  let Z (i : ℕ) (ω : ℕ → Sample) := ω i
  have hZ (i : ℕ) : MeasurePreserving (Z i) P Q :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => Q) i
  have hIndep : iIndepFun Z P := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => (hZ i).measurable)).2 ?_
    change P.map (fun x => x) = Measure.infinitePi (fun i => P.map (Z i))
    rw [Measure.map_id']
    have hm : (fun i => P.map (Z i)) = (fun _ : ℕ => Q) :=
      funext fun i => (hZ i).map_eq
    rw [hm]
  let G : Set (Sample → ℝ) := {g | ∃ s a, g = test s a}
  have hzero : (0 : Sample → ℝ) ∈ G := by
    refine ⟨∅, 0, ?_⟩
    ext x
    simp [test]
  have hG : ∀ g ∈ G, Measurable g ∧ BddAbove (range fun x => |g x|) ∧
      Integrable g Q ∧ (∫ x, g x ∂Q) = 0 := by
    rintro g ⟨s, a, rfl⟩
    have hz := test_ae_zero s a
    refine ⟨measurable_const.indicator s.finite_toSet.measurableSet, test_bdd s a,
      (integrable_congr hz).mpr (integrable_zero Sample ℝ volume), ?_⟩
    simpa using integral_congr_ae hz
  obtain ⟨ω, hω⟩ := (h (ℕ → Sample) Sample P Q Z hZ hIndep G hzero hG
    δ δ_pos δ_tendsto).exists
  have hbound (n : ℕ) (hn : 1 ≤ n) :
      1 ≤ sSup ((fun g : Sample → ℝ => |(∑ i ∈ Finset.range n, g (Z i ω)) / Real.sqrt n|) ''
        {g ∈ G | OMA.S_mo_364845.uniformNorm g ≤ δ n}) := by
    have hn' : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn')
    have hδ : 0 ≤ δ n := (δ_pos n).le
    apply le_csSup
    · refine ⟨(n : ℝ) * δ n / Real.sqrt n, ?_⟩
      rintro _ ⟨g, ⟨hg, hnorm⟩, rfl⟩
      change |(∑ i ∈ Finset.range n, g (Z i ω)) / Real.sqrt n| ≤ _
      rw [abs_div, abs_of_nonneg hsqrt.le]
      apply div_le_div_of_nonneg_right _ hsqrt.le
      calc
        |∑ i ∈ Finset.range n, g (Z i ω)| ≤
            ∑ i ∈ Finset.range n, |g (Z i ω)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range n, δ n := Finset.sum_le_sum fun i _ =>
          (le_csSup (hG g hg).2.1 ⟨Z i ω, rfl⟩).trans hnorm
        _ = (n : ℝ) * δ n := by simp
    · let s := (Finset.range n).image (fun i => Z i ω)
      refine ⟨test s (δ n), ⟨⟨s, δ n, rfl⟩, ?_⟩, ?_⟩
      · apply csSup_le (range_nonempty _)
        rintro _ ⟨x, rfl⟩
        simpa [abs_of_nonneg hδ] using abs_test_le s (δ n) x
      · have heval (i : ℕ) (hi : i ∈ Finset.range n) : test s (δ n) (Z i ω) = δ n := by
          exact Set.indicator_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩) _
        change |(∑ i ∈ Finset.range n, test s (δ n) (Z i ω)) / Real.sqrt n| = 1
        rw [Finset.sum_congr rfl heval]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) hsqrt.le)]
        rw [δ, if_neg hn'.ne']
        field_simp
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hlt : ∀ᶠ n in atTop,
      sSup ((fun g : Sample → ℝ => |(∑ i ∈ Finset.range n, g (Z i ω)) / Real.sqrt n|) ''
        {g ∈ G | OMA.S_mo_364845.uniformNorm g ≤ δ n}) < 1 :=
    hω.eventually (gt_mem_nhds zero_lt_one)
  have hfalse : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hlt, eventually_ge_atTop (1 : ℕ)] with n hnlt hn
    exact (not_lt_of_ge (hbound n hn)) hnlt
  exact hfalse.exists.choose_spec
