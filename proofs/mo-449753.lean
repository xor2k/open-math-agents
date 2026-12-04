import OMAStatements.S_mo_449753

open OMA.S_mo_449753
open Set MeasureTheory Filter
open scoped BoundedContinuousFunction ENNReal Topology

namespace HalfLineProof

private lemma intervalMeasure_le {a b : ℝ} (ha : 0 ≤ a) :
    volume.restrict (Ioc a b) ≤ halfVolume :=
  Measure.restrict_mono (fun _ hx => lt_of_le_of_lt ha hx.1) le_rfl

private lemma integralNorm_le {f : ℝ → ℝ} (hf : MemLp f 2 halfVolume)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in Ioc a b, ‖f x‖) ≤ (eLpNorm f 2 halfVolume).toReal * Real.sqrt (b - a) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hμ : μ univ = ENNReal.ofReal (b - a) := by
    simp [μ, Real.volume_Ioc]
  have hfm : MemLp f 2 μ := hf.mono_measure (intervalMeasure_le ha)
  have hm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := 1) (q := 2) (by norm_num) hfm.aestronglyMeasurable
  have hm' : eLpNorm f 1 μ ≤ eLpNorm f 2 halfVolume *
      ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ) := by
    rw [hμ] at hm
    simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one] at hm
    norm_num at hm
    exact hm.trans (mul_le_mul_left (eLpNorm_mono_measure f (intervalMeasure_le ha)) _)
  have hfin : eLpNorm f 2 halfVolume * ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have h := ENNReal.toReal_mono hfin hm'
  rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm hfm.aestronglyMeasurable,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ← Real.sqrt_eq_rpow] at h
  exact h

private lemma pair_diff {u : HalfLine → ℝ} {g : ℝ → ℝ} (h : SobolevPair u g)
    (x y : HalfLine) :
    dist (u x) (u y) ≤ (eLpNorm g 2 halfVolume).toReal * Real.sqrt (dist x y) := by
  have aux (a b : HalfLine) (hab : a ≤ b) :
      dist (u b) (u a) ≤ (eLpNorm g 2 halfVolume).toReal * Real.sqrt (dist b a) := by
    change (a : ℝ) ≤ (b : ℝ) at hab
    rw [Real.dist_eq, ← Real.norm_eq_abs, h.2.2 a b hab]
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact (intervalIntegral.norm_integral_le_integral_norm hab).trans <| by
      rw [intervalIntegral.integral_of_le hab]
      exact integralNorm_le h.2.1 a.property hab
  rcases le_total x y with hxy | hyx
  · rw [dist_comm (u x) (u y), dist_comm x y]
    exact aux x y hxy
  · exact aux y x hyx

private lemma pair_bound {u : HalfLine → ℝ} {g : ℝ → ℝ} (h : SobolevPair u g)
    (x : HalfLine) : |u x| ≤ sobolevNorm u g := by
  let a : ℝ := x
  let μ : Measure ℝ := volume.restrict (Ioc a (a + 1))
  have hμ : μ univ = 1 := by simp [μ, Real.volume_Ioc]
  let : IsFiniteMeasure μ := ⟨by rw [hμ]; simp⟩
  let G := (eLpNorm g 2 halfVolume).toReal
  have hg : 0 ≤ G := ENNReal.toReal_nonneg
  have hfm : MemLp (extendZero u) 2 μ := h.1.mono_measure (intervalMeasure_le x.property)
  have h_int : Integrable (fun y => ‖extendZero u y‖) μ :=
    (hfm.integrable (by norm_num)).norm
  have h_ae : ∀ᵐ y ∂μ, |u x| - G ≤ ‖extendZero u y‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc a (a + 1)) measurableSet_Ioc] with y hy
    have hy0 : 0 ≤ y := le_trans x.property hy.1.le
    let z : HalfLine := ⟨y, hy0⟩
    have hd : dist x z ≤ 1 := by
      rw [dist_comm, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1.le)]
      linarith [hy.2]
    have hs : Real.sqrt (dist x z) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hd
    have hu := (pair_diff h x z).trans (mul_le_of_le_one_right hg hs)
    rw [Real.dist_eq] at hu
    have ht := abs_add_le (u x - u z) (u z)
    rw [sub_add_cancel] at ht
    rw [extendZero, dif_pos hy0, Real.norm_eq_abs]
    change |u x| - G ≤ |u z|
    linarith
  have hk := integral_mono_ae (integrable_const (|u x| - G)) h_int h_ae
  rw [integral_const, Measure.real, hμ, ENNReal.toReal_one, one_smul] at hk
  have hf := integralNorm_le h.1 x.property (show a ≤ a + 1 by linarith)
  change |u x| - G ≤ ∫ y in Ioc a (a + 1), ‖extendZero u y‖ at hk
  have hlen : a + 1 - a = 1 := by ring
  rw [hlen, Real.sqrt_one, mul_one] at hf
  unfold sobolevNorm
  have htotal := hk.trans hf
  change |u x| - (eLpNorm g 2 halfVolume).toReal ≤ _ at htotal
  linarith

private lemma pair_continuous {u : HalfLine → ℝ} {g : ℝ → ℝ} (h : SobolevPair u g) :
    Continuous u := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  let G := (eLpNorm g 2 halfVolume).toReal
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  have hp : 0 < ε / (G + 1) := div_pos hε (by linarith)
  refine ⟨(ε / (G + 1)) ^ 2, by positivity, ?_⟩
  intro y hy
  have hs : Real.sqrt (dist y x) < ε / (G + 1) := by
    have := Real.sqrt_lt_sqrt (dist_nonneg : 0 ≤ dist y x) hy
    rwa [Real.sqrt_sq hp.le] at this
  calc
    dist (u y) (u x) ≤ G * Real.sqrt (dist y x) := pair_diff h y x
    _ ≤ (G + 1) * Real.sqrt (dist y x) := by gcongr; linarith
    _ < ε := by
      calc
        _ < (G + 1) * (ε / (G + 1)) := mul_lt_mul_of_pos_left hs (by linarith)
        _ = ε := by field_simp

private noncomputable def weight (x : HalfLine) : ℝ := (1 + (x : ℝ))⁻¹

private lemma weight_pos (x : HalfLine) : 0 < weight x :=
  inv_pos.mpr (by linarith [show 0 ≤ (x : ℝ) from x.property])

private lemma weight_le_one (x : HalfLine) : weight x ≤ 1 := by
  unfold weight
  rw [inv_le_one₀ (by linarith [show 0 ≤ (x : ℝ) from x.property])]
  linarith [show 0 ≤ (x : ℝ) from x.property]

private lemma weight_continuous : Continuous weight := by
  unfold weight
  exact (continuous_const.add continuous_subtype_val).inv₀ (fun x => by
    have := x.property
    change 0 ≤ (x : ℝ) at this
    change 1 + (x : ℝ) ≠ 0
    linarith)

private lemma eventually_above (T : ℝ) :
    ∀ᶠ p : OnePoint HalfLine in 𝓝 OnePoint.infty,
      p = OnePoint.infty ∨ ∃ x : HalfLine, p = (x : OnePoint HalfLine) ∧ T < (x : ℝ) := by
  let K : Set HalfLine := {x | (x : ℝ) ≤ T}
  have hK : IsClosed K := isClosed_le continuous_subtype_val continuous_const
  have hc : IsCompact K := by
    apply (Topology.IsEmbedding.isCompact_iff Topology.IsEmbedding.subtypeVal).mpr
    have he : Subtype.val '' K = Icc (0 : ℝ) T := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.property, hx⟩
      · intro ht
        exact ⟨⟨t, ht.1⟩, ht.2, rfl⟩
    rw [he]
    exact isCompact_Icc
  apply OnePoint.hasBasis_nhds_infty.eventually_iff.mpr
  refine ⟨K, ⟨hK, hc⟩, ?_⟩
  rintro p (⟨x, hx, rfl⟩ | hp)
  · exact Or.inr ⟨x, rfl, lt_of_not_ge hx⟩
  · exact Or.inl (mem_singleton_iff.mp hp)

private noncomputable def wholeValue (u : HalfLine → ℝ) : OnePoint HalfLine → ℝ :=
  fun p => OnePoint.elim p 0 (fun x => weight x * u x)

private lemma tail_small {ι : Type*} (u : ι → HalfLine → ℝ)
    {C ε : ℝ} (hε : 0 < ε)
    (hu : ∀ i x, |u i x| ≤ C) :
    ∀ᶠ p : OnePoint HalfLine in 𝓝 OnePoint.infty, ∀ i, |wholeValue (u i) p| < ε := by
  filter_upwards [eventually_above (C / ε)] with p hp i
  rcases hp with rfl | ⟨x, rfl, hx⟩
  · change |(0 : ℝ)| < ε
    simpa
  · change |weight x * u i x| < ε
    rw [abs_mul, abs_of_pos (weight_pos x)]
    have hden : 0 < 1 + (x : ℝ) := by linarith [show 0 ≤ (x : ℝ) from x.property]
    have hcut := (div_lt_iff₀ hε).mp hx
    calc
      weight x * |u i x| ≤ weight x * C :=
        mul_le_mul_of_nonneg_left (hu i x) (weight_pos x).le
      _ = C / (1 + (x : ℝ)) := by rw [weight, div_eq_mul_inv, mul_comm]
      _ < ε := (div_lt_iff₀ hden).mpr (by nlinarith)

private lemma whole_continuous {u : HalfLine → ℝ} {g : ℝ → ℝ} (h : SobolevPair u g) :
    Continuous (wholeValue u) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  induction p using OnePoint.rec with
  | infty =>
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tail_small (fun _ : Unit => u) hε (fun _ => pair_bound h)] with p hp
    simpa [Real.dist_eq, wholeValue] using hp ()
  | coe x =>
    apply OnePoint.continuousAt_coe.mpr
    exact (weight_continuous.mul (pair_continuous h)).continuousAt

private lemma whole_abs_le {u : HalfLine → ℝ} {g : ℝ → ℝ} (h : SobolevPair u g)
    (p : OnePoint HalfLine) : |wholeValue u p| ≤ sobolevNorm u g := by
  induction p using OnePoint.rec with
  | infty =>
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  | coe x =>
    change |weight x * u x| ≤ _
    rw [abs_mul, abs_of_pos (weight_pos x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le_one x)).trans (pair_bound h x)

private noncomputable def liftSobolev (u : Sobolev) : OnePoint HalfLine →ᵇ ℝ := by
  classical
  let g := u.property.choose
  have hg : SobolevPair u.1 g := u.property.choose_spec
  exact BoundedContinuousFunction.mkOfBound ⟨wholeValue u.1, whole_continuous hg⟩
    (2 * sobolevNorm u.1 g) (fun p q => by
      change dist (wholeValue u.1 p) (wholeValue u.1 q) ≤ _
      rw [Real.dist_eq]
      have hp := whole_abs_le hg p
      have hq := whole_abs_le hg q
      calc
        _ ≤ |wholeValue u.1 p| + |wholeValue u.1 q| := by
          simpa [sub_eq_add_neg] using abs_add_le (wholeValue u.1 p) (-wholeValue u.1 q)
        _ ≤ _ := by linarith)

private lemma lift_apply (u : Sobolev) (p : OnePoint HalfLine) :
    liftSobolev u p = wholeValue u.1 p := rfl

private def sobolevBall (R : ℝ) : Set Sobolev :=
  {u | ∃ g, SobolevPair u.1 g ∧ sobolevNorm u.1 g ≤ R}

private lemma ball_bound {R : ℝ} {u : Sobolev} (hu : u ∈ sobolevBall R) (x : HalfLine) :
    |u.1 x| ≤ max R 0 := by
  obtain ⟨g, hg, hR⟩ := hu
  exact (pair_bound hg x).trans (hR.trans (le_max_left _ _))

private lemma weighted_diff {R : ℝ} {u : Sobolev} (hu : u ∈ sobolevBall R)
    (x y : HalfLine) :
    dist (weight x * u.1 x) (weight y * u.1 y) ≤
      max R 0 * (dist (weight x) (weight y) + Real.sqrt (dist x y)) := by
  obtain ⟨g, hg, hR⟩ := hu
  let G := (eLpNorm g 2 halfVolume).toReal
  have hG : G ≤ max R 0 := by
    have ha : 0 ≤ (eLpNorm (extendZero u.1) 2 halfVolume).toReal := ENNReal.toReal_nonneg
    exact (le_add_of_nonneg_left ha).trans (hR.trans (le_max_left _ _))
  have hd := pair_diff hg x y
  rw [Real.dist_eq] at hd
  rw [Real.dist_eq, Real.dist_eq (weight x) (weight y)]
  have he : weight x * u.1 x - weight y * u.1 y =
      weight x * (u.1 x - u.1 y) + (weight x - weight y) * u.1 y := by ring
  rw [he]
  calc
    _ ≤ |weight x * (u.1 x - u.1 y)| + |(weight x - weight y) * u.1 y| := abs_add_le _ _
    _ ≤ max R 0 * Real.sqrt (dist x y) + |weight x - weight y| * max R 0 := by
      rw [abs_mul, abs_mul, abs_of_pos (weight_pos x)]
      exact add_le_add
        ((mul_le_of_le_one_left (abs_nonneg _) (weight_le_one x)).trans
          (hd.trans (mul_le_mul_of_nonneg_right hG (Real.sqrt_nonneg _))))
        (mul_le_mul_of_nonneg_left (ball_bound ⟨g, hg, hR⟩ y) (abs_nonneg _))
    _ = _ := by ring

private lemma compact_lift (R : ℝ) :
    IsCompact (closure (liftSobolev '' sobolevBall R)) := by
  let C := max R 0
  let A := liftSobolev '' sobolevBall R
  apply BoundedContinuousFunction.arzela_ascoli (Icc (-C) C) isCompact_Icc A
  · intro f p hf
    obtain ⟨u, hu, rfl⟩ := hf
    obtain ⟨g, hg, hR⟩ := hu
    apply abs_le.mp
    rw [lift_apply]
    exact (whole_abs_le hg p).trans (hR.trans (le_max_left _ _))
  · intro p
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    induction p using OnePoint.rec with
    | infty =>
      filter_upwards [tail_small (fun u : sobolevBall R => u.val.val) hε
        (fun u => ball_bound u.property)] with q hq f
      obtain ⟨u, hu, he⟩ := f.property
      rw [← he, lift_apply, lift_apply, dist_comm, Real.dist_eq]
      change |wholeValue u.val q - 0| < ε
      rw [sub_zero]
      exact hq ⟨u, hu⟩
    | coe x =>
      rw [OnePoint.nhds_coe_eq, Filter.eventually_map]
      let b : HalfLine → ℝ :=
        fun y => C * (dist (weight x) (weight y) + Real.sqrt (dist x y))
      have hb : Continuous b := continuous_const.mul
        ((continuous_const.dist weight_continuous).add (continuous_const.dist continuous_id).sqrt)
      have hbx : b x < ε := by simpa [b] using hε
      have hev : ∀ᶠ y in 𝓝 x, b y < ε :=
        (isOpen_lt hb continuous_const).mem_nhds hbx
      filter_upwards [hev] with y hy f
      obtain ⟨u, hu, he⟩ := f.property
      rw [← he, lift_apply, lift_apply]
      exact (weighted_diff hu x y).trans_lt hy

private def inclusion : C(HalfLine, OnePoint HalfLine) :=
  ⟨OnePoint.some, OnePoint.continuous_coe⟩

private noncomputable def embedding (u : Sobolev) : HalfLine →ᵇ ℝ :=
  (liftSobolev u).compContinuous inclusion

private lemma embedding_apply (u : Sobolev) (x : HalfLine) :
    embedding u x = weight x * u.1 x := rfl

private lemma compact_embedding (R : ℝ) :
    IsCompact (closure (embedding '' sobolevBall R)) := by
  let F : (OnePoint HalfLine →ᵇ ℝ) → (HalfLine →ᵇ ℝ) := fun f => f.compContinuous inclusion
  have hF : Continuous F := BoundedContinuousFunction.continuous_compContinuous inclusion
  have hc := (compact_lift R).image hF
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro f ⟨u, hu, rfl⟩
  exact ⟨liftSobolev u, subset_closure ⟨u, hu, rfl⟩, rfl⟩

end HalfLineProof

open HalfLineProof

theorem OMA.solution : type_of% @OMA.S_mo_449753.main := by
  refine ⟨weight, embedding, weight_continuous, weight_pos, embedding_apply, ?_, ?_, compact_embedding⟩
  · intro u v huv
    apply Subtype.ext
    funext x
    have h := congrArg (fun f : HalfLine →ᵇ ℝ => f x) huv
    rw [embedding_apply, embedding_apply] at h
    exact mul_left_cancel₀ (weight_pos x).ne' h
  · intro u g hg
    apply (BoundedContinuousFunction.norm_le
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg : 0 ≤ sobolevNorm u.1 g)).mpr
    intro x
    change ‖liftSobolev u (x : OnePoint HalfLine)‖ ≤ _
    rw [lift_apply, Real.norm_eq_abs]
    exact whole_abs_le hg _
