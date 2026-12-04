import OMAStatements.S_mo_153813

open OMA.S_mo_153813
open MeasureTheory

private lemma splitDensitySet {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (S T : Set X) (hS : MeasurableSet S) (hT : MeasurableSet T) :
    μ S = μ (S \ T) + μ (S ∩ T) := by
  have heq : (S \ T) ∪ (S ∩ T) = S := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hd : Disjoint (S \ T) (S ∩ T) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact hx.2 hy.2
  calc
    μ S = μ ((S \ T) ∪ (S ∩ T)) := congrArg μ heq.symm
    _ = _ := measure_union hd (hS.inter hT)

theorem OMA.solution : type_of% @OMA.S_mo_153813.main := by
  classical
  intro n f hf hP c q hc hct hq A hA hqa
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | c ≤ f x}
  let P := volume.withDensity f
  let : IsProbabilityMeasure P := hP
  have hS : MeasurableSet S := measurableSet_le measurable_const hf
  have hSA : P S ≤ P A := hq.trans_le hqa
  have hparts : P (S \ A) ≤ P (A \ S) := by
    have hadd := hSA
    rw [splitDensitySet P S A hS hA, splitDensitySet P A S hA hS,
      Set.inter_comm A S] at hadd
    exact (ENNReal.add_le_add_iff_right (measure_ne_top P (S ∩ A))).mp hadd
  have hlo : c * volume (S \ A) ≤ P (S \ A) := by
    rw [withDensity_apply _ (hS.diff hA)]
    have hi : (∫⁻ _ in S \ A, c ∂volume) ≤ ∫⁻ x in S \ A, f x ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hS.diff hA)] with x hx
      exact hx.1
    simpa only [lintegral_const, Measure.restrict_apply_univ] using hi
  have hhi : P (A \ S) ≤ c * volume (A \ S) := by
    rw [withDensity_apply _ (hA.diff hS)]
    have hi : (∫⁻ x in A \ S, f x ∂volume) ≤ ∫⁻ _ in A \ S, c ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hA.diff hS)] with x hx
      exact le_of_not_ge hx.2
    simpa only [lintegral_const, Measure.restrict_apply_univ] using hi
  have hv : volume (S \ A) ≤ volume (A \ S) := by
    have hmul := hlo.trans (hparts.trans hhi)
    have hinv : c⁻¹ * c = 1 := ENNReal.inv_mul_cancel hc.ne' hct
    have hscaled := mul_le_mul_right hmul c⁻¹
    simpa only [← mul_assoc, hinv, one_mul] using hscaled
  change volume S ≤ volume A
  rw [splitDensitySet volume S A hS hA, splitDensitySet volume A S hA hS,
    Set.inter_comm A S]
  exact add_le_add_left hv _
