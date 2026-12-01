import OMAStatements.S_mo_460463
import Mathlib

open Filter MeasureTheory Set
open scoped ENNReal

namespace OMA.P_mo_460463

open OMA.S_mo_460463

private lemma volume_segment_eq_zero (a b : ℂ) : volume (segment ℝ a b) = 0 := by
  refine measure_mono_null ?_ (Measure.addHaar_affineSubspace volume
    (affineSpan ℝ ({a, b} : Set ℂ)) ?_)
  · rw [segment_eq_image_lineMap]
    rintro z ⟨r, _, rfl⟩
    exact AffineMap.lineMap_mem_affineSpan_pair r a b
  · intro h
    have hdim := (collinear_pair ℝ a b).finrank_le_one
    rw [← direction_affineSpan, h, AffineSubspace.direction_top, finrank_top,
      Complex.finrank_real_complex] at hdim
    omega

end OMA.P_mo_460463

open OMA.S_mo_460463 OMA.P_mo_460463

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460463.main) := by
  classical
  rintro ⟨density, -, h⟩
  let μ : Measure ℂ := volume.withDensity density
  change IsProbabilityMeasure μ ∧ μ diskᶜ = 0 ∧
    (∀ U : Set ℂ, IsOpen U → Tendsto (fun n : ℕ ↦ proportion n (U ∩ disk)) atTop
      (nhds (μ (U ∩ disk)).toReal)) at h
  obtain ⟨hprob, hcompl, hlim⟩ := h
  let : IsProbabilityMeasure μ := hprob

  -- The chords for positive indices are contained in a countable union of segments.
  let roots (n : ℕ) := Polynomial.nthRootsFinset n (1 : ℂ)
  let chords : Set ℂ := ⋃ n : ℕ, ⋃ a : ↥(roots n), ⋃ b : ↥(roots n), segment ℝ (a : ℂ) b
  have hnull : volume chords = 0 := by
    exact measure_iUnion_null fun n ↦ measure_iUnion_null fun a ↦
      measure_iUnion_null fun b ↦ volume_segment_eq_zero a b
  have hsub (n : ℕ) (hn : 0 < n) : intersections n ⊆ chords := by
    rintro z ⟨_, s, t, hs, _, _, hzs, _⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := hs
    have ha' : a ∈ roots n := (Polynomial.mem_nthRootsFinset hn 1).2 ha
    have hb' : b ∈ roots n := (Polynomial.mem_nthRootsFinset hn 1).2 hb
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨⟨a, ha'⟩, mem_iUnion.2 ⟨⟨b, hb'⟩, hzs⟩⟩⟩

  have hμnull : μ chords = 0 := withDensity_absolutelyContinuous volume density hnull
  obtain ⟨U, hU, hUopen, hUmeasure⟩ := chords.exists_isOpen_lt_of_lt (μ := μ) 1
    (by simpa only [hμnull] using (zero_lt_one : (0 : ℝ≥0∞) < 1))
  have hdisk : μ disk = 1 := by
    have htotal := measure_add_measure_compl (μ := μ) (s := disk)
      Metric.isClosed_closedBall.measurableSet
    simpa only [hcompl, add_zero, measure_univ] using htotal
  have hfull := hlim univ isOpen_univ
  simp only [univ_inter, hdisk, ENNReal.toReal_one] at hfull

  have heq : (fun n : ℕ ↦ proportion n (U ∩ disk)) =ᶠ[atTop]
      (fun n : ℕ ↦ proportion n disk) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hndisk : intersections n ⊆ disk := fun _ hz ↦ hz.1
    have hnU : intersections n ⊆ U ∩ disk := subset_inter ((hsub n hn).trans hU) hndisk
    simp only [proportion, inter_eq_left.mpr hnU, inter_eq_left.mpr hndisk]
  have hUone : (μ (U ∩ disk)).toReal = 1 :=
    tendsto_nhds_unique (hlim U hUopen) (hfull.congr' heq.symm)
  have hlt : μ (U ∩ disk) < 1 := (measure_mono inter_subset_left).trans_lt hUmeasure
  have hreal := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.one_ne_top).2 hlt
  simp only [hUone, ENNReal.toReal_one, lt_self_iff_false] at hreal
