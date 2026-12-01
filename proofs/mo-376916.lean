import OMAStatements.S_mo_376916
import Mathlib

open MeasureTheory Metric

theorem OMA.solution : type_of% @OMA.S_mo_376916.main := by
  intro E _ _ _ _ _
  constructor
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let f : unitInterval → E := fun t => (t : ℝ) • v
    have hf : Measurable f := (continuous_subtype_val.smul continuous_const).measurable
    have hfinj : Function.Injective f :=
      (smul_left_injective ℝ hv).comp Subtype.val_injective
    refine ⟨Measure.map f volume, Measure.isProbabilityMeasure_map hf.aemeasurable, ?_⟩
    intro x
    rw [Measure.map_apply hf (measurableSet_singleton x)]
    exact (Set.subsingleton_singleton.preimage hfinj).measure_zero volume
  · intro hdim μ g hg hball
    obtain ⟨R, f, hR, hbounded, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) hdim
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have houter : 0 < 1 / 2 + R := by linarith
    have hdisjoint : Pairwise fun i j => Disjoint (ball (f i) (1 / 2)) (ball (f j) (1 / 2)) := by
      intro i j hij
      apply ball_disjoint_ball
      calc
        (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
        _ ≤ dist (f i) (f j) := by simpa only [dist_eq_norm] using hsep hij
    have hsubset : (⋃ i, ball (f i) (1 / 2)) ⊆ ball (0 : E) (1 / 2 + R) := by
      refine Set.iUnion_subset fun i => ball_subset_ball' ?_
      rw [dist_zero_right]
      exact add_le_add le_rfl (hbounded i)
    apply (hg _ houter).2.not_ge
    calc
      ⊤ = μ (⋃ i, ball (f i) (1 / 2)) := by
        rw [measure_iUnion hdisjoint fun _ => measurableSet_ball]
        simp_rw [hball _ _ hhalf]
        exact (ENNReal.tsum_const_eq_top_of_ne_zero (hg _ hhalf).1.ne').symm
      _ ≤ μ (ball (0 : E) (1 / 2 + R)) := measure_mono hsubset
      _ = g (1 / 2 + R) := hball _ _ houter
