import OMAStatements.S_mo_316528

open MeasureTheory Set OMA.S_mo_316528
open scoped ENNReal

private lemma ballLaw_probability {n : ℕ} {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (ballLaw n R) := by
  constructor
  rw [ballLaw, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne

private lemma measurable_radial {n : ℕ} : Measurable (@radial n) := by
  have hf : Measurable (fun x : Space n => ⌊‖x‖ / 2⌋) :=
    Int.measurable_floor.comp (measurable_norm.div_const 2)
  have hc : Measurable (fun x : Space n => (⌊‖x‖ / 2⌋ : ℝ)) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp hf
  unfold radial
  exact ((measurable_norm.sub (measurable_const.mul hc)).div measurable_norm).smul measurable_id

private lemma radial_eq_self {n : ℕ} {x : Space n} (hx : ‖x‖ < 2) : radial x = x := by
  by_cases h : x = 0
  · simp [h, radial]
  have hf : ⌊‖x‖ / 2⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨by positivity, by linarith⟩
  simp [radial, hf, norm_ne_zero_iff.mpr h]

private lemma measurable_remainder {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (q : Rounding n Ω) : Measurable (fun z : Ω × Space n => q.remainder z.1 z.2) :=
  measurable_snd.sub q.measurable

private lemma one_le_pointCount {n : ℕ} {L : Submodule ℤ (Space n)} {c z : Space n}
    {r : ℝ} (hz : z ∈ L) (hne : z ≠ 0) (hd : dist z c ≤ r) :
    1 ≤ pointCount L c r := by
  let a : L := ⟨z, hz⟩
  rw [← Measure.count_singleton a]
  exact measure_mono (singleton_subset_iff.mpr ⟨hne, hd⟩)

-- Equivariance identifies the zero cell with one representative from each lattice orbit.
private lemma volume_zero_cell {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (q : Rounding n Ω) (ω : Ω) :
    volume {x | q.point ω x = 0} = volume (Metric.ball (0 : Space n) 1) := by
  let : DiscreteTopology (q.lattice ω) := q.discrete ω
  let : Countable (q.lattice ω) := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  let : VAddInvariantMeasure (q.lattice ω) (Space n) volume :=
    ⟨fun a _ hs => (measurePreserving_add_left volume (a : Space n)).measure_preimage
      hs.nullMeasurableSet⟩
  have hmeas : MeasurableSet {x | q.point ω x = 0} :=
    measurableSet_eq_fun (q.measurable.comp measurable_prodMk_left) measurable_const
  have hdom : IsAddFundamentalDomain (q.lattice ω) {x | q.point ω x = 0} volume := by
    refine IsAddFundamentalDomain.mk' hmeas.nullMeasurableSet (fun x => ?_)
    let a : q.lattice ω := ⟨q.point ω x, q.member ω x⟩
    refine ⟨-a, ?_, ?_⟩
    · change q.point ω ((↑(-a) : Space n) + x) = 0
      rw [q.translate]
      change -(q.point ω x) + q.point ω x = 0
      exact neg_add_cancel _
    · intro b hb
      change q.point ω ((b : Space n) + x) = 0 at hb
      rw [q.translate] at hb
      exact Subtype.ext (eq_neg_of_add_eq_zero_left hb)
  rw [← hdom.covolume_eq_volume volume, q.covolume]

private lemma ballLaw_zero_cell_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (q : Rounding n Ω) (ω : Ω) {R : ℝ} (hR : 0 < R) :
    ballLaw n R {x | q.point ω x = 0} ≤ ((ENNReal.ofReal R)^n)⁻¹ := by
  let B : Space n → ℝ → Set (Space n) := Metric.ball
  have hvol : volume (B 0 R) = (ENNReal.ofReal R)^n * volume (B 0 1) := by
    simpa [B, finrank_euclideanSpace, ENNReal.ofReal_pow hR.le] using
      (volume : Measure (Space n)).addHaar_ball_of_pos 0 hR
  have h0 : volume (B 0 1) ≠ 0 := (Metric.measure_ball_pos volume _ zero_lt_one).ne'
  have ht : volume (B 0 1) ≠ ∞ := measure_ball_lt_top.ne
  calc
    _ ≤ (volume (B 0 R))⁻¹ * volume {x | q.point ω x = 0} := by
      rw [ballLaw, Measure.smul_apply, smul_eq_mul]
      gcongr
      exact Measure.restrict_le_self
    _ = _ := by
      rw [volume_zero_cell, hvol, ENNReal.mul_inv (.inr ht) (.inr h0),
        ENNReal.inv_mul_cancel_right h0 ht]

-- Tonelli interchanges the lattice average and the spatial average.
private lemma product_measure_le {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]
    {S : Set (Ω × X)} (hS : MeasurableSet S) {b : ℝ≥0∞}
    (h : ∀ᵐ x ∂ν, μ {ω | (ω, x) ∈ S} ≤ b) : (μ.prod ν) S ≤ b := by
  rw [Measure.prod_apply_symm hS]
  exact (lintegral_mono_ae h).trans_eq (by simp)

private lemma fractionBound_of_mean {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {R : ℝ} (hR : 0 < R)
    {S : Set (Ω × Space n)} (hS : MeasurableSet S) {b : ℝ≥0∞}
    (hb : (μ.prod (ballLaw n R)) S ≤ b) : FractionBound μ R S b := by
  let := ballLaw_probability (n := n) hR
  rw [Measure.prod_apply hS] at hb
  refine ⟨hb, fun η hη => ?_⟩
  have hm := measurable_measure_prodMk_left (ν := ballLaw n R) hS
  exact (meas_ge_le_lintegral_div hm.aemeasurable (ENNReal.ofReal_pos.mpr hη).ne'
      ENNReal.ofReal_ne_top).trans
    (ENNReal.div_le_div_right hb _)

private lemma measure_le_ball_mean {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L : Ω → Submodule ℤ (Space n)} (hmean : BallMean μ L)
    {T : Set Ω} (hT : MeasurableSet T) {c : Space n} {r : ℝ} (hr : 0 < r)
    (hcount : ∀ ω ∈ T, 1 ≤ pointCount (L ω) c r) :
    μ T ≤ (ENNReal.ofReal r)^n := by
  classical
  rw [← hmean c r hr, ← lintegral_indicator_one hT]
  apply lintegral_mono
  intro ω
  by_cases h : ω ∈ T
  · simpa only [indicator_of_mem h, Pi.one_apply] using hcount ω h
  · simp [indicator_of_notMem h]

private lemma small_bound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q : Rounding n Ω)
    (hmean : BallMean μ q.lattice) {R : ℝ} (hR : 0 < R) (hR1 : R < 1) :
    FractionBound μ R {z | radial z.2 ≠ q.remainder z.1 z.2} ((ENNReal.ofReal R)^n) := by
  let := ballLaw_probability (n := n) hR
  let S : Set (Ω × Space n) := {z | radial z.2 ≠ q.remainder z.1 z.2}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun (measurable_radial.comp measurable_snd) (measurable_remainder q)).compl
  apply fractionBound_of_mean μ hR hS
  apply product_measure_le μ (ballLaw n R) hS
  have ha : ∀ᵐ x ∂ballLaw n R, x ∈ Metric.ball (0 : Space n) R :=
    Measure.ae_smul_measure (ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet) _
  filter_upwards [ha] with x hx
  have hnorm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
  apply measure_le_ball_mean hmean (hS.preimage measurable_prodMk_right) hR (c := x)
  intro ω hω
  have hne : q.point ω x ≠ 0 := by
    intro hz
    exact hω (by
      rw [radial_eq_self (hnorm.trans (hR1.trans (by norm_num))), Rounding.remainder, hz, sub_zero])
  apply one_le_pointCount (q.member ω x) hne
  rw [dist_comm]
  exact (q.nearest ω x 0 (Submodule.zero_mem _)).trans (by simpa using hnorm.le)

private lemma large_bound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q : Rounding n Ω)
    (hmean : BallMean μ q.lattice) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (g : Space n → Space n) (hg : Measurable g) :
    FractionBound μ R {z | dist (g z.2) (q.remainder z.1 z.2) < ε}
      (((ENNReal.ofReal R)^n)⁻¹ + (ENNReal.ofReal ε)^n) := by
  let ν := ballLaw n R
  let : IsProbabilityMeasure ν := ballLaw_probability hR
  let S : Set (Ω × Space n) := {z | dist (g z.2) (q.remainder z.1 z.2) < ε}
  let Z : Set (Ω × Space n) := {z | q.point z.1 z.2 = 0}
  have hS : MeasurableSet S :=
    measurableSet_lt ((hg.comp measurable_snd).dist (measurable_remainder q)) measurable_const
  have hZ : MeasurableSet Z := measurableSet_eq_fun q.measurable measurable_const
  apply fractionBound_of_mean μ hR hS
  have hzero : (μ.prod ν) Z ≤ ((ENNReal.ofReal R)^n)⁻¹ := by
    rw [Measure.prod_apply hZ]
    exact (lintegral_mono (fun ω => ballLaw_zero_cell_le q ω hR)).trans_eq (by simp)
  have hnonzero : (μ.prod ν) (S \ Z) ≤ (ENNReal.ofReal ε)^n := by
    apply product_measure_le μ ν (hS.diff hZ)
    refine Filter.Eventually.of_forall (fun x => ?_)
    apply measure_le_ball_mean hmean ((hS.diff hZ).preimage measurable_prodMk_right) hε
      (c := x - g x)
    intro ω hω
    have hne : q.point ω x ≠ 0 := hω.2
    have hd : dist (g x) (x - q.point ω x) < ε := hω.1
    apply one_le_pointCount (q.member ω x) hne
    rw [← dist_sub_left x, sub_sub_cancel]
    exact (dist_comm _ _).le.trans hd.le
  calc
    (μ.prod ν) S ≤ (μ.prod ν) (Z ∪ (S \ Z)) :=
      measure_mono (fun z hz => by
        by_cases h : z ∈ Z
        · exact Or.inl h
        · exact Or.inr ⟨hz, h⟩)
    _ ≤ (μ.prod ν) Z + (μ.prod ν) (S \ Z) := measure_union_le _ _
    _ ≤ _ := add_le_add hzero hnonzero

theorem OMA.solution : type_of% @OMA.S_mo_316528.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _ Ω _ μ _ q hmean
    refine ⟨fun R hR hR1 => small_bound μ q hmean hR hR1, ?_, ?_⟩
    · intro R ε hR hε _ g hg
      exact large_bound μ q hmean (zero_lt_one.trans hR) hε g hg
    · intro R ε hR hε _
      exact large_bound μ q hmean (zero_lt_one.trans hR) hε radial measurable_radial
  · intro R hR hR1
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hR.le hR1
  · intro R ε hR hε hε1
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (zero_lt_one.trans hR).le) (inv_lt_one_of_one_lt₀ hR)
    simpa only [zero_add] using h.add (tendsto_pow_atTop_nhds_zero_of_lt_one hε.le hε1)
