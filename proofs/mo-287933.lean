import OMAStatements.S_mo_287933

/-!
Linear growth of the expected maximum number of disks pierced by a single line in ℝ³.
-/

open MeasureTheory Set
open scoped ENNReal

namespace MO287933

abbrev E := OMA.S_mo_287933.E
abbrev Center := OMA.S_mo_287933.Center
abbrev Normal := OMA.S_mo_287933.Normal
abbrev Disk := OMA.S_mo_287933.Disk
abbrev pierces := @OMA.S_mo_287933.pierces
abbrev achievable := @OMA.S_mo_287933.achievable
noncomputable abbrev maxHits := @OMA.S_mo_287933.maxHits
noncomputable abbrev centerMass := OMA.S_mo_287933.centerMass
noncomputable abbrev diskLaw := OMA.S_mo_287933.diskLaw
noncomputable abbrev expected := OMA.S_mo_287933.expected

lemma centerMass_apply {R : ℝ} (s : Set (Center R)) :
    centerMass R s = volume (Subtype.val '' s) := by
  have hme : MeasurableEmbedding (Subtype.val : Center R → E) :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet
  rw [centerMass, OMA.S_mo_287933.centerMass, hme.comap_apply]

lemma centerMass_univ_ne_zero {R : ℝ} (hR : 0 < R) : centerMass R Set.univ ≠ 0 := by
  rw [centerMass_apply Set.univ, Subtype.coe_image_univ]
  have hsub : Metric.ball (0 : E) R ⊆ Metric.closedBall (0 : E) R := Metric.ball_subset_closedBall
  have hne : (Metric.ball (0 : E) R).Nonempty := Metric.nonempty_ball.mpr hR
  have hpos : volume (Metric.ball (0 : E) R) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume hne
  intro hzero
  apply hpos
  exact le_antisymm (hzero ▸ measure_mono hsub) bot_le

lemma centerMass_univ_ne_top (R : ℝ) : centerMass R Set.univ ≠ ⊤ := by
  rw [centerMass_apply Set.univ, Subtype.coe_image_univ]
  exact measure_closedBall_lt_top.ne

lemma toSphere_univ_ne_zero : ((volume : Measure E).toSphere) Set.univ ≠ 0 :=
  Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)

lemma toSphere_univ_ne_top : ((volume : Measure E).toSphere) Set.univ ≠ ⊤ :=
  measure_ne_top _ Set.univ

lemma diskLaw_isProbabilityMeasure {R : ℝ} (hR : 0 < R) : IsProbabilityMeasure (diskLaw R) := by
  refine ⟨?_⟩
  rw [diskLaw, OMA.S_mo_287933.diskLaw, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.inv_mul_cancel (centerMass_univ_ne_zero hR) (centerMass_univ_ne_top R),
    ENNReal.inv_mul_cancel toSphere_univ_ne_zero toSphere_univ_ne_top, one_mul]

noncomputable def e0 : E :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = 0 then (1 : ℝ) else 0)

lemma norm_e0 : ‖e0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [e0]

lemma inner_e0_self : inner ℝ e0 e0 = 1 := by
  rw [PiLp.inner_apply]
  simp [e0]

def Uc (R : ℝ) : Set (Center R) :=
  {c : Center R | ‖(c : E)‖ < 1 / 4}

def Un : Set Normal :=
  {w : Normal | (1 / 2 : ℝ) < inner ℝ e0 (w : E)}

def goodSet (R : ℝ) : Set (Disk R) :=
  Uc R ×ˢ Un

lemma isOpen_Uc (R : ℝ) : IsOpen (Uc R) :=
  isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const

lemma isOpen_Un : IsOpen Un :=
  isOpen_lt continuous_const (Continuous.inner continuous_const continuous_subtype_val)

lemma measurableSet_goodSet (R : ℝ) : MeasurableSet (goodSet R) :=
  (isOpen_Uc R).measurableSet.prod isOpen_Un.measurableSet

lemma centerMass_Uc_ne_zero {R : ℝ} (hR : 1 < R) : centerMass R (Uc R) ≠ 0 := by
  rw [centerMass_apply (Uc R)]
  have himg : Subtype.val '' Uc R = Metric.ball (0 : E) (1 / 4) := by
    ext x
    simp only [Set.mem_image, Uc, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨⟨x, _⟩, hx, rfl⟩
      exact hx
    · intro hx
      exact ⟨⟨x, by rw [Metric.mem_closedBall, dist_zero_right]; linarith⟩, hx, rfl⟩
  rw [himg]
  exact Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr (by norm_num))

lemma toSphere_Un_ne_zero : ((volume : Measure E).toSphere) Un ≠ 0 := by
  have hne : Un.Nonempty := by
    refine ⟨⟨e0, by simp [norm_e0]⟩, ?_⟩
    change (1 / 2 : ℝ) < inner ℝ e0 e0
    rw [inner_e0_self]
    norm_num
  exact isOpen_Un.measure_ne_zero _ hne

lemma diskLaw_goodSet_pos {R : ℝ} (hR : 1 < R) : 0 < (diskLaw R (goodSet R)).toReal := by
  have : IsProbabilityMeasure (diskLaw R) := diskLaw_isProbabilityMeasure (by linarith)
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [diskLaw, OMA.S_mo_287933.diskLaw, goodSet, Measure.prod_prod,
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  refine mul_ne_zero (mul_ne_zero ?_ (centerMass_Uc_ne_zero hR))
    (mul_ne_zero ?_ toSphere_Un_ne_zero)
  · exact ENNReal.inv_ne_zero.mpr (centerMass_univ_ne_top R)
  · exact ENNReal.inv_ne_zero.mpr toSphere_univ_ne_top

lemma pierces_e0_of_mem_goodSet {R : ℝ} {d : Disk R} (hd : d ∈ goodSet R) :
    pierces (0, e0) d := by
  rcases hd with ⟨hc, hw⟩
  change ‖(d.1 : E)‖ < 1 / 4 at hc
  change (1 / 2 : ℝ) < inner ℝ e0 (d.2 : E) at hw
  have hw_norm : ‖(d.2 : E)‖ = 1 := by simp
  have hinner_abs : |inner ℝ e0 (d.2 : E)| = inner ℝ e0 (d.2 : E) :=
    abs_of_pos (by linarith)
  have hinner_le : |inner ℝ e0 (d.2 : E)| ≤ 1 := by
    calc
      |inner ℝ e0 (d.2 : E)| ≤ ‖e0‖ * ‖(d.2 : E)‖ := abs_real_inner_le_norm e0 d.2.1
      _ = 1 := by rw [norm_e0, hw_norm, mul_one]
  have hc_inner : |inner ℝ ((d.1 : E) - 0) (d.2 : E)| < 1 / 4 := by
    rw [sub_zero]
    calc
      |inner ℝ (d.1 : E) (d.2 : E)| ≤ ‖(d.1 : E)‖ * ‖(d.2 : E)‖ :=
        abs_real_inner_le_norm d.1.1 d.2.1
      _ = ‖(d.1 : E)‖ := by rw [hw_norm, mul_one]
      _ < 1 / 4 := hc
  have htri : ‖(inner ℝ e0 (d.2 : E)) • ((0 : E) - d.1.1) +
      (inner ℝ (d.1.1 - 0) (d.2 : E)) • e0‖ ≤
      |inner ℝ e0 (d.2 : E)| * ‖(d.1 : E)‖ + |inner ℝ ((d.1 : E) - 0) (d.2 : E)| * ‖e0‖ := by
    calc
      ‖(inner ℝ e0 (d.2 : E)) • ((0 : E) - d.1.1) + (inner ℝ (d.1.1 - 0) (d.2 : E)) • e0‖
        ≤ ‖(inner ℝ e0 (d.2 : E)) • ((0 : E) - d.1.1)‖ +
            ‖(inner ℝ (d.1.1 - 0) (d.2 : E)) • e0‖ := norm_add_le _ _
      _ = |inner ℝ e0 (d.2 : E)| * ‖(d.1 : E)‖ +
            |inner ℝ ((d.1 : E) - 0) (d.2 : E)| * ‖e0‖ := by
          rw [norm_smul, norm_smul, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
  have hmul : |inner ℝ e0 (d.2 : E)| * ‖(d.1 : E)‖ < 1 / 4 := by
    have h1 : |inner ℝ e0 (d.2 : E)| * ‖(d.1 : E)‖ ≤ 1 * ‖(d.1 : E)‖ :=
      mul_le_mul_of_nonneg_right hinner_le (norm_nonneg _)
    linarith
  have h2 : |inner ℝ ((d.1 : E) - 0) (d.2 : E)| * ‖e0‖ < 1 / 4 := by
    rw [norm_e0, mul_one]
    exact hc_inner
  change ‖(inner ℝ e0 d.2.1) • ((0 : E) - d.1.1) +
    (inner ℝ (d.1.1 - 0) d.2.1) • e0‖ < |inner ℝ e0 d.2.1|
  linarith

lemma isOpen_pierces (R : ℝ) (n : ℕ) (l : E × E) (i : Fin n) :
    IsOpen {d : Fin n → Disk R | pierces l (d i)} := by
  have heval : Continuous (fun d : Fin n → Disk R => d i) := continuous_apply i
  have hc_center : Continuous (fun d : Fin n → Disk R => (d i).1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp heval)
  have hc_normal : Continuous (fun d : Fin n → Disk R => (d i).2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp heval)
  have hc_l1 : Continuous (fun _ : Fin n → Disk R => l.1) := continuous_const
  have hc_l2 : Continuous (fun _ : Fin n → Disk R => l.2) := continuous_const
  have hc1 : Continuous (fun d : Fin n → Disk R =>
      ‖(inner ℝ l.2 (d i).2.1) • (l.1 - (d i).1.1) +
        (inner ℝ ((d i).1.1 - l.1) (d i).2.1) • l.2‖) := by
    refine Continuous.norm (Continuous.add ?_ ?_)
    · exact (Continuous.inner (𝕜 := ℝ) hc_l2 hc_normal).smul (hc_l1.sub hc_center)
    · exact (Continuous.inner (𝕜 := ℝ) (hc_center.sub hc_l1) hc_normal).smul hc_l2
  have hc2 : Continuous (fun d : Fin n → Disk R => |inner ℝ l.2 (d i).2.1|) :=
    (Continuous.inner (𝕜 := ℝ) hc_l2 hc_normal).abs
  exact isOpen_lt hc1 hc2

lemma isOpen_achievable (R : ℝ) (n : ℕ) (s : Finset (Fin n)) :
    IsOpen {d : Fin n → Disk R | achievable d s} := by
  have heq : {d : Fin n → Disk R | achievable d s} =
      ⋃ l : E × E, ⋂ i ∈ s, {d : Fin n → Disk R | pierces l (d i)} := by
    ext d
    simp [achievable, OMA.S_mo_287933.achievable]
  rw [heq]
  exact isOpen_iUnion fun l => isOpen_biInter_finset fun i _ => isOpen_pierces R n l i

private lemma measurable_sup' {α X : Type*} [MeasurableSpace X]
    (t : Finset α) (ht : t.Nonempty) (f : α → X → ℕ)
    (hf : ∀ a ∈ t, Measurable (f a)) :
    Measurable (fun x => t.sup' ht (fun a => f a x)) := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfun : (fun x => (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) (fun b => f b x)) =
        fun x => max (f a x) (s.sup' hs (fun b => f b x)) := by
      ext x
      rw [Finset.sup'_cons]
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a _)).max
      (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

lemma measurable_maxHits (R : ℝ) (n : ℕ) :
    Measurable (fun d : Fin n → Disk R => maxHits d) := by
  classical
  refine measurable_sup' Finset.univ Finset.univ_nonempty _ fun s _ => ?_
  exact Measurable.ite (isOpen_achievable R n s).measurableSet measurable_const measurable_const

lemma maxHits_le (R : ℝ) (n : ℕ) (d : Fin n → Disk R) : maxHits d ≤ n := by
  classical
  refine Finset.sup'_le _ _ fun s _ => ?_
  split_ifs
  · exact (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
  · exact Nat.zero_le n

lemma integrable_maxHits {R : ℝ} (hR : 0 < R) (n : ℕ) :
    Integrable (fun d : Fin n → Disk R => (maxHits d : ℝ))
      (Measure.pi fun _ : Fin n => diskLaw R) := by
  have : IsProbabilityMeasure (diskLaw R) := diskLaw_isProbabilityMeasure hR
  refine Integrable.of_bound ?_ (n : ℝ) ?_
  · exact (measurable_from_top.comp (measurable_maxHits R n)).aestronglyMeasurable
  · filter_upwards with d
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (maxHits_le R n d)

end MO287933

theorem OMA.solution : type_of% @OMA.S_mo_287933.main := by
  intro R hR
  have : IsProbabilityMeasure (MO287933.diskLaw R) :=
    MO287933.diskLaw_isProbabilityMeasure (by linarith)
  refine ⟨(MO287933.diskLaw R (MO287933.goodSet R)).toReal, 1,
    MO287933.diskLaw_goodSet_pos hR, one_pos, 0, fun n _ => ?_⟩
  let P : Measure (Fin n → MO287933.Disk R) := Measure.pi fun _ => MO287933.diskLaw R
  have hint_max := MO287933.integrable_maxHits (by linarith : 0 < R) n
  constructor
  · let g : Fin n → (Fin n → MO287933.Disk R) → ℝ :=
      fun i d => (MO287933.goodSet R).indicator (fun _ => (1 : ℝ)) (d i)
    have hS_meas : MeasurableSet (MO287933.goodSet R) := MO287933.measurableSet_goodSet R
    have hint_single : Integrable ((MO287933.goodSet R).indicator (fun _ => (1 : ℝ)))
        (MO287933.diskLaw R) :=
      (integrable_const (1 : ℝ)).indicator hS_meas
    have hint_g : ∀ i ∈ (Finset.univ : Finset (Fin n)), Integrable (g i) P :=
      fun i _ => MeasureTheory.integrable_comp_eval hint_single
    have hint_sum : Integrable (fun d => ∑ i : Fin n, g i d) P :=
      integrable_finsetSum _ hint_g
    have hle_pt : ∀ d : Fin n → MO287933.Disk R, ∑ i : Fin n, g i d ≤ (MO287933.maxHits d : ℝ) := by
      intro d
      classical
      let s : Finset (Fin n) := Finset.univ.filter (fun i => d i ∈ MO287933.goodSet R)
      have hsum_eq : ∑ i : Fin n, g i d = (s.card : ℝ) := by
        simp only [g, Set.indicator_apply, s, Finset.sum_boole]
      have hach : MO287933.achievable d s := by
        refine ⟨(0, MO287933.e0), fun i hi => ?_⟩
        rw [Finset.mem_filter] at hi
        exact MO287933.pierces_e0_of_mem_goodSet hi.2
      have hcard_le : s.card ≤ MO287933.maxHits d := by
        have h1 : (if MO287933.achievable d s then s.card else 0) ≤ MO287933.maxHits d :=
          Finset.le_sup' (fun t : Finset (Fin n) =>
            if MO287933.achievable d t then t.card else 0) (Finset.mem_univ s)
        simpa [hach] using h1
      rw [hsum_eq]
      exact Nat.cast_le.mpr hcard_le
    have hmono : ∫ d, ∑ i : Fin n, g i d ∂P ≤ MO287933.expected R n :=
      integral_mono hint_sum hint_max hle_pt
    have hsum_int : ∫ d, ∑ i : Fin n, g i d ∂P = ∑ i : Fin n, ∫ d, g i d ∂P :=
      integral_finsetSum _ hint_g
    have hgi_int : ∀ i : Fin n,
        ∫ d, g i d ∂P = (MO287933.diskLaw R (MO287933.goodSet R)).toReal := by
      intro i
      dsimp only [P, g]
      rw [MeasureTheory.integral_comp_eval
        (μ := fun _ : Fin n => MO287933.diskLaw R)
        (aestronglyMeasurable_const.indicator hS_meas)]
      change ∫ x, (MO287933.goodSet R).indicator (1 : MO287933.Disk R → ℝ) x ∂MO287933.diskLaw R =
        (MO287933.diskLaw R (MO287933.goodSet R)).toReal
      rw [MeasureTheory.integral_indicator_one hS_meas, Measure.real_def]
    rw [hsum_int] at hmono
    simp only [hgi_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmono
    linarith
  · have hle_pt : ∀ d : Fin n → MO287933.Disk R, (MO287933.maxHits d : ℝ) ≤ (n : ℝ) :=
      fun d => Nat.cast_le.mpr (MO287933.maxHits_le R n d)
    have hmono : MO287933.expected R n ≤ ∫ _ : Fin n → MO287933.Disk R, (n : ℝ) ∂P :=
      integral_mono hint_max (integrable_const _) hle_pt
    simpa [Measure.real_def] using hmono
