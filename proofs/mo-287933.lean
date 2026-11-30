import OMAStatements.S_mo_287933
import Mathlib

namespace OMA.P_mo_287933

open OMA.S_mo_287933 MeasureTheory
open scoped ENNReal

lemma isOpen_achievable {R : ℝ} {n : ℕ} (s : Finset (Fin n)) :
    IsOpen {d : Fin n → Disk R | achievable d s} := by
  have : {d : Fin n → Disk R | achievable d s} =
      ⋃ l : E × E, ⋂ i ∈ s, {d : Fin n → Disk R | pierces l (d i)} := by
    ext d; simp [achievable]
  rw [this]
  refine isOpen_iUnion fun l => isOpen_biInter_finset fun i _ => ?_
  unfold pierces
  exact isOpen_lt (by fun_prop) (by fun_prop)

lemma measurable_maxHits {R : ℝ} {n : ℕ} :
    Measurable (fun d : Fin n → Disk R => maxHits d) := by
  classical
  have : (fun d : Fin n → Disk R => maxHits d) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun s : Finset (Fin n) => fun d => if achievable d s then s.card else 0) := by
    funext d
    rw [Finset.sup'_apply]
    simp only [maxHits]
  rw [this]
  refine Finset.measurable_sup' _ fun s _ => ?_
  exact Measurable.ite (isOpen_achievable s).measurableSet measurable_const measurable_const

lemma maxHits_le {R : ℝ} {n : ℕ} (d : Fin n → Disk R) : maxHits d ≤ n := by
  classical
  unfold maxHits
  refine Finset.sup'_le _ _ fun s _ => ?_
  split_ifs
  · simpa using Finset.card_le_univ s
  · exact Nat.zero_le _

lemma le_maxHits {R : ℝ} {n : ℕ} (d : Fin n → Disk R) (s : Finset (Fin n))
    (hs : achievable d s) : s.card ≤ maxHits d := by
  classical
  unfold maxHits
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ s))
  simp [hs]

/-- the third basis vector -/
noncomputable def e3 : E := EuclideanSpace.single 2 1

lemma norm_e3 : ‖e3‖ = 1 := by simp [e3]

/-- small centers and normals near e3 -/
def T (R : ℝ) : Set (Disk R) :=
  (Subtype.val ⁻¹' Metric.ball (0 : E) (1 / 4)) ×ˢ (Subtype.val ⁻¹' Metric.ball e3 (1 / 4))

lemma measurableSet_T (R : ℝ) : MeasurableSet (T R) :=
  (measurableSet_ball.preimage measurable_subtype_coe).prod
    (measurableSet_ball.preimage measurable_subtype_coe)

lemma pierces_of_mem {R : ℝ} (d : Disk R) (hd : d ∈ T R) : pierces ((0 : E), e3) d := by
  obtain ⟨hc, hw⟩ := hd
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hc hw
  have hw1 : ‖(d.2 : E)‖ = 1 := by simp
  set c : E := d.1.val
  set w : E := d.2.val
  have hw' : ‖w - e3‖ < 1 / 4 := by rwa [← dist_eq_norm]
  have ht1 : |inner ℝ e3 w - 1| < 1 / 4 := by
    have h1 : inner ℝ e3 w - 1 = inner ℝ e3 (w - e3) := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_e3]; ring
    rw [h1]
    calc |inner ℝ e3 (w - e3)| ≤ ‖e3‖ * ‖w - e3‖ := abs_real_inner_le_norm _ _
      _ < 1 / 4 := by rw [norm_e3, one_mul]; exact hw'
  have ht2 : |inner ℝ e3 w| ≤ 1 := by
    calc |inner ℝ e3 w| ≤ ‖e3‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [norm_e3, hw1, one_mul]
  have ht3 : 3 / 4 < |inner ℝ e3 w| := by
    rw [abs_lt] at ht1
    rw [abs_of_pos (by linarith)]; linarith
  have hcw : |inner ℝ (c - 0) w| ≤ ‖c‖ := by
    calc |inner ℝ (c - 0) w| ≤ ‖c - 0‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ = ‖c‖ := by rw [sub_zero, hw1, mul_one]
  show ‖(inner ℝ e3 w) • ((0 : E) - c) + (inner ℝ (c - 0) w) • e3‖ < |inner ℝ e3 w|
  calc ‖(inner ℝ e3 w) • ((0 : E) - c) + (inner ℝ (c - 0) w) • e3‖
      ≤ ‖(inner ℝ e3 w) • ((0 : E) - c)‖ + ‖(inner ℝ (c - 0) w) • e3‖ := norm_add_le _ _
    _ = |inner ℝ e3 w| * ‖c‖ + |inner ℝ (c - 0) w| := by
        rw [norm_smul, norm_smul, norm_e3, zero_sub, norm_neg, Real.norm_eq_abs,
          Real.norm_eq_abs, mul_one]
    _ ≤ 1 * ‖c‖ + ‖c‖ := by gcongr
    _ < |inner ℝ e3 w| := by linarith

lemma cm_apply (R : ℝ) (s : Set (Center R)) :
    centerMass R s = volume (Subtype.val '' s) :=
  (MeasurableEmbedding.subtype_coe measurableSet_closedBall).comap_apply _ _

lemma cm_finite (R : ℝ) : IsFiniteMeasure (centerMass R) :=
  ⟨by rw [cm_apply, Set.image_univ, Subtype.range_coe]; exact measure_closedBall_lt_top⟩

lemma cm_ball_pos {R : ℝ} (hR : 1 < R) :
    0 < centerMass R (Subtype.val ⁻¹' Metric.ball (0 : E) (1 / 4)) := by
  rw [cm_apply, Subtype.image_preimage_coe]
  have hsub : Metric.ball (0 : E) (1 / 4) ⊆ Metric.closedBall 0 R ∩ Metric.ball 0 (1 / 4) := by
    intro x hx
    refine ⟨?_, hx⟩
    have := Metric.mem_ball.1 hx
    rw [Metric.mem_closedBall]; linarith
  exact lt_of_lt_of_le (Metric.measure_ball_pos _ _ (by norm_num)) (measure_mono hsub)

lemma cm_neZero {R : ℝ} (hR : 1 < R) : NeZero (centerMass R) :=
  ⟨fun h => by
    have := cm_ball_pos hR
    rw [h] at this
    simp at this⟩

lemma sph_neZero : NeZero (volume : Measure E).toSphere :=
  ⟨Measure.toSphere_ne_zero _⟩

lemma U_pos : 0 < (volume : Measure E).toSphere (Subtype.val ⁻¹' Metric.ball e3 (1 / 4)) := by
  refine IsOpen.measure_pos _ (Metric.isOpen_ball.preimage continuous_subtype_val) ?_
  refine ⟨⟨e3, by simp [norm_e3]⟩, ?_⟩
  simp

lemma diskLaw_prob {R : ℝ} (hR : 1 < R) : IsProbabilityMeasure (diskLaw R) := by
  haveI := cm_finite R
  haveI := cm_neZero hR
  haveI := sph_neZero
  unfold diskLaw
  infer_instance

lemma diskLaw_T_pos {R : ℝ} (hR : 1 < R) : 0 < (diskLaw R) (T R) := by
  haveI := cm_finite R
  haveI := cm_neZero hR
  unfold diskLaw T
  rw [Measure.prod_prod]
  refine ENNReal.mul_pos ?_ ?_
  · rw [Measure.smul_apply, smul_eq_mul]
    refine mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) (cm_ball_pos hR).ne'
  · rw [Measure.smul_apply, smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 (measure_ne_top _ _)) U_pos.ne'

end OMA.P_mo_287933

open OMA.P_mo_287933 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_287933.main := by
  intro R hR
  haveI := diskLaw_prob hR
  set p := (OMA.S_mo_287933.diskLaw R).real (T R) with hp
  have hp0 : 0 < p := by
    rw [hp, measureReal_def]
    exact ENNReal.toReal_pos (diskLaw_T_pos hR).ne' (measure_ne_top _ _)
  refine ⟨p, 1, hp0, one_pos, 0, fun n _ => ?_⟩
  set μ := Measure.pi (fun _ : Fin n => OMA.S_mo_287933.diskLaw R)
  have hF : Measurable (fun d : Fin n → OMA.S_mo_287933.Disk R =>
      ((OMA.S_mo_287933.maxHits d : ℕ) : ℝ)) :=
    measurable_from_nat.comp measurable_maxHits
  have hInt : Integrable (fun d : Fin n → OMA.S_mo_287933.Disk R =>
      ((OMA.S_mo_287933.maxHits d : ℕ) : ℝ)) μ := by
    refine Integrable.of_bound hF.aestronglyMeasurable (n : ℝ) (ae_of_all _ fun d => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.2 (maxHits_le d)
  constructor
  · have hsum : ∀ d : Fin n → OMA.S_mo_287933.Disk R,
        (∑ i : Fin n, (Function.eval i ⁻¹' T R).indicator (1 : (Fin n → OMA.S_mo_287933.Disk R) → ℝ) d) ≤
          ((OMA.S_mo_287933.maxHits d : ℕ) : ℝ) := by
      intro d
      classical
      have e : (∑ i : Fin n, (Function.eval i ⁻¹' T R).indicator (1 : (Fin n → OMA.S_mo_287933.Disk R) → ℝ) d) =
          ((Finset.univ.filter (fun i => d i ∈ T R)).card : ℝ) := by
        simp [Set.indicator_apply]
      rw [e]
      exact_mod_cast le_maxHits d _ ⟨((0 : OMA.S_mo_287933.E), e3), fun i hi =>
        pierces_of_mem _ (Finset.mem_filter.1 hi).2⟩
    have hI : ∀ i : Fin n, Integrable
        ((Function.eval i ⁻¹' T R).indicator (1 : (Fin n → OMA.S_mo_287933.Disk R) → ℝ)) μ := fun i =>
      (integrable_const (1 : ℝ)).indicator ((measurableSet_T R).preimage (measurable_pi_apply i))
    have h1 := integral_mono (integrable_finsetSum _ fun i _ => hI i) hInt hsum
    rw [integral_finsetSum _ fun i _ => hI i] at h1
    have h2 : ∀ i : Fin n, ∫ d, (Function.eval i ⁻¹' T R).indicator (1 : (Fin n → OMA.S_mo_287933.Disk R) → ℝ) d ∂μ = p := by
      intro i
      rw [integral_indicator_one ((measurableSet_T R).preimage (measurable_pi_apply i)),
        measureReal_def, hp, measureReal_def]
      congr 1
      exact (measurePreserving_eval (fun _ : Fin n => OMA.S_mo_287933.diskLaw R) i).measure_preimage
          (measurableSet_T R).nullMeasurableSet
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    unfold OMA.S_mo_287933.expected
    linarith
  · have h1 := integral_mono hInt (integrable_const (n : ℝ)) (fun d =>
      (Nat.cast_le.2 (maxHits_le d) : ((OMA.S_mo_287933.maxHits d : ℕ) : ℝ) ≤ (n : ℝ)))
    unfold OMA.S_mo_287933.expected
    simpa using h1
