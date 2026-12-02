import OMAStatements.S_arxiv_2103_15003

open MeasureTheory
open scoped ENNReal

namespace OMA

open Classical in
private theorem boundedOverlap {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (I : ι → Set X) (C : ℝ≥0∞)
    (hI : ∀ j, MeasurableSet (I j))
    (hC : ∀ x ∈ ⋃ j, I j,
      ((Finset.univ.filter (fun j => x ∈ I j)).card : ℝ≥0∞) ≤ C) :
    C⁻¹ * ∑ j, μ (I j) ≤ μ (⋃ j, I j) := by
  let f (j : ι) := (I j).indicator (fun _ : X => (1 : ℝ≥0∞))
  let U := ⋃ j, I j
  have hf (j : ι) : Measurable (f j) := measurable_const.indicator (hI j)
  have hcount (x : X) :
      ∑ j, f j x = ((Finset.univ.filter (fun j => x ∈ I j)).card : ℝ≥0∞) := by
    simp [f, Set.indicator]
  have hsum : ∑ j, μ (I j) ≤ C * μ U := by
    calc
      ∑ j, μ (I j) = ∫⁻ x, ∑ j, f j x ∂μ := by
        rw [lintegral_finsetSum _ (fun j _ => hf j)]
        simp [f, hI]
      _ ≤ ∫⁻ x, U.indicator (fun _ => C) x ∂μ := by
        apply lintegral_mono
        intro x
        change (∑ j, f j x) ≤ U.indicator (fun _ => C) x
        rw [hcount]
        by_cases hx : x ∈ U
        · simpa only [Set.indicator_of_mem hx] using hC x hx
        · have hn (j : ι) : x ∉ I j := fun hj => hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
          simp [hn, hx]
      _ = C * μ U := lintegral_indicator_const (MeasurableSet.iUnion hI) C
  by_cases h0 : C = 0
  · have hs : ∑ j, μ (I j) = 0 := le_antisymm (by simpa [h0] using hsum) bot_le
    simp [hs]
  by_cases htop : C = ∞
  · simp [htop]
  exact (ENNReal.inv_mul_le_iff h0 htop).2 hsum

open Classical in
private theorem regularlyDistributed {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (I : ι → Set X) (B₀ B₁ C₁ : ℝ)
    (hI : ∀ j, MeasurableSet (I j))
    (hs : ∀ j, B₀ ≤ μ.real (I j) ∧ μ.real (I j) ≤ B₁)
    (hc : ((Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)).card : ℝ) ≤
      C₁ * Fintype.card ι) :
    B₀ / (B₁ * C₁) * ∑ j, μ.real (I j) ≤ μ.real (⋃ j, I j) := by
  let U := ⋃ j, I j
  let pairs := Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  obtain ⟨j₀⟩ := hι
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨j₀⟩
  have hB₁ : 0 ≤ B₁ := measureReal_nonneg.trans (hs j₀).2
  have hC₁ : 0 ≤ C₁ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg pairs.card).trans hc) hn
  by_cases hB₀nonpos : B₀ ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hB₀nonpos (mul_nonneg hB₁ hC₁))
      (Finset.sum_nonneg fun _ _ => measureReal_nonneg)).trans measureReal_nonneg
  have hB₀ := lt_of_not_ge hB₀nonpos
  have hfinite (j : ι) : μ (I j) ≠ ∞ := by
    intro ht
    have := hB₀.trans_le (hs j).1
    simp [Measure.real, ht] at this
  have hUne : μ U ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (measure_iUnion_le I)
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.2 fun j _ => hfinite j
  by_cases hCzero : C₁ = 0
  · simp [hCzero, measureReal_nonneg]
  have hden : 0 < B₁ * C₁ := mul_pos (hB₀.trans_le ((hs j₀).1.trans (hs j₀).2))
    (lt_of_le_of_ne hC₁ (Ne.symm hCzero))
  let t := B₁ * C₁ / B₀
  have ht : 0 < t := div_pos hden hB₀
  let f (x : X) := ∑ j, (I j).indicator (fun _ => (1 : ℝ)) x
  let g (x : X) := ∑ p : ι × ι, (I p.1 ∩ I p.2).indicator (fun _ => (1 : ℝ)) x
  have hf : Integrable f μ :=
    integrable_finsetSum _ fun j _ => (integrableOn_const (hfinite j)).integrable_indicator (hI j)
  have hfi : ∫ x, f x ∂μ = ∑ j, μ.real (I j) := by
    unfold f
    rw [integral_finsetSum _ (fun j _ =>
      (integrableOn_const (hfinite j)).integrable_indicator (hI j))]
    simp [hI]
  have hg (p : ι × ι) : Integrable ((I p.1 ∩ I p.2).indicator (fun _ => (1 : ℝ))) μ := by
    have hne := ne_top_of_le_ne_top (hfinite p.1)
      (measure_mono (Set.inter_subset_left : I p.1 ∩ I p.2 ⊆ I p.1))
    exact (integrableOn_const hne).integrable_indicator ((hI p.1).inter (hI p.2))
  have hgi : ∫ x, g x ∂μ = ∑ p : ι × ι, μ.real (I p.1 ∩ I p.2) := by
    unfold g
    rw [integral_finsetSum _ (fun p _ => hg p)]
    simp [hI]
  have hsq (x : X) : f x * f x = g x := by
    unfold f g
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h₁ : x ∈ I p.1 <;> by_cases h₂ : x ∈ I p.2 <;>
      simp [Set.indicator, Set.mem_inter_iff, h₁, h₂]
  have hgBound : (∫ x, g x ∂μ) ≤ B₁ * (C₁ * Fintype.card ι) := by
    rw [hgi]
    calc
      ∑ p : ι × ι, μ.real (I p.1 ∩ I p.2) = ∑ p ∈ pairs, μ.real (I p.1 ∩ I p.2) := by
        symm
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p _
        split_ifs with hp
        · rfl
        · simp [Set.not_nonempty_iff_eq_empty.mp hp]
      _ ≤ ∑ _p ∈ pairs, B₁ := Finset.sum_le_sum fun p _ =>
        (measureReal_mono Set.inter_subset_left (hfinite p.1)).trans (hs p.1).2
      _ = B₁ * (pairs.card : ℝ) := by simp [mul_comm]
      _ ≤ B₁ * (C₁ * Fintype.card ι) := mul_le_mul_of_nonneg_left hc hB₁
  have hfBound : B₀ * (Fintype.card ι : ℝ) ≤ ∫ x, f x ∂μ := by
    rw [hfi]
    simpa [mul_comm] using (Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => (hs j).1))
  have hg_le_f : (∫ x, g x ∂μ) ≤ t * ∫ x, f x ∂μ := by
    calc
      (∫ x, g x ∂μ) ≤ B₁ * (C₁ * Fintype.card ι) := hgBound
      _ = t * (B₀ * Fintype.card ι) := by
        dsimp [t]
        field_simp
      _ ≤ t * ∫ x, f x ∂μ := mul_le_mul_of_nonneg_left hfBound ht.le
  let k := U.indicator (fun _ => t ^ 2)
  have hU : MeasurableSet U := MeasurableSet.iUnion hI
  have hk : Integrable k μ :=
    (integrableOn_const hUne).integrable_indicator hU
  have hkInt : (∫ x, k x ∂μ) = t ^ 2 * μ.real U := by
    rw [show k = U.indicator (fun _ => t ^ 2) from rfl, integral_indicator_const _ hU,
      smul_eq_mul, mul_comm]
  have hgInt : Integrable g μ := integrable_finsetSum _ (fun p _ => hg p)
  -- Integrate the nonnegative square of the multiplicity minus t over the union.
  have hcompare : (∫ x, 2 * t * f x ∂μ) ≤ ∫ x, g x + k x ∂μ := by
    refine integral_mono (hf.const_mul (2 * t)) (hgInt.add hk) fun x => ?_
    change 2 * t * f x ≤ g x + k x
    rw [← hsq x]
    by_cases hx : x ∈ U
    · simp only [k, Set.indicator_of_mem hx]
      nlinarith [sq_nonneg (f x - t)]
    · have hnot (j : ι) : x ∉ I j := fun hj => hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
      simp [f, k, hx, hnot]
  rw [integral_const_mul, integral_add hgInt hk, hkInt] at hcompare
  have ht_le : t * (∫ x, f x ∂μ) ≤ t * (t * μ.real U) := by
    linear_combination hcompare + hg_le_f
  have hfinal := (inv_mul_le_iff₀ ht).2 ((mul_le_mul_iff_of_pos_left ht).mp ht_le)
  simpa only [hfi, t, inv_div] using hfinal

end OMA

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15003.main := by
  constructor
  · intro m ι _ I C hI hC
    exact boundedOverlap volume I C hI hC
  · intro m ι _ I B₀ B₁ C₁ hI hs hc
    exact regularlyDistributed volume I B₀ B₁ C₁ hI hs hc
