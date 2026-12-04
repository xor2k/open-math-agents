import OMAStatements.S_mo_497566
open OMA.S_mo_497566
open MeasureTheory ProbabilityTheory Metric Filter Set
open scoped NNReal ENNReal Topology

private noncomputable def omaBump (r : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  {p : ℝ × ℝ | dist p.1 p.2 ≤ r}.indicator
    (fun _ => (ENNReal.ofReal (2 * r))⁻¹) p

private lemma omaMeasurableBump (r : ℝ) : Measurable (omaBump r) :=
  measurable_const.indicator (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)

private lemma omaBumpSwap (r x y : ℝ) : omaBump r (x, y) = omaBump r (y, x) := by
  simp [omaBump, Set.indicator, dist_comm x y]

private lemma omaBumpIntegral (ν : Measure ℝ) (r x : ℝ) :
    (∫⁻ y, omaBump r (x, y) ∂ν) = intervalRatio ν x r := by
  have he : (fun y => omaBump r (x, y)) =
      (closedBall x r).indicator (fun _ => (ENNReal.ofReal (2 * r))⁻¹) := by
    funext y
    simp [omaBump, Set.indicator, Metric.mem_closedBall, dist_comm x y]
  rw [he, lintegral_indicator_const measurableSet_closedBall]
  simp [intervalRatio, Real.volume_closedBall, div_eq_mul_inv, mul_comm]

private lemma omaMeasurableRatio {Ω : Type*} [MeasurableSpace Ω]
    (κ : Kernel Ω ℝ) [IsFiniteKernel κ] (r : ℝ) :
    Measurable (fun p : Ω × ℝ => intervalRatio (κ p.1) p.2 r) := by
  let k : Kernel (Ω × ℝ) ℝ := ⟨fun p => κ p.1, κ.measurable.comp measurable_fst⟩
  let _ : IsFiniteKernel k := by
    obtain ⟨C, hC, h⟩ := ‹IsFiniteKernel κ›.1
    exact ⟨⟨C, hC, fun p => h p.1⟩⟩
  have hm : Measurable (Function.uncurry (fun (p : Ω × ℝ) (y : ℝ) => omaBump r (p.2, y))) :=
    (omaMeasurableBump r).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h := Measurable.lintegral_kernel_prod_right (κ := k) hm
  simpa only [omaBumpIntegral, k, Kernel.coe_mk] using h

private lemma omaOpenBound (ν : Measure ℝ) [IsFiniteMeasure ν] (U : Set ℝ)
    (hU : IsOpen U) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n) :
    ν U ≤ liminf (fun n => ∫⁻ x in U, intervalRatio ν x (r n)) atTop := by
  let g (n : ℕ) (y : ℝ) := ∫⁻ x in U, omaBump (r n) (y, x)
  have hg (n : ℕ) : Measurable (g n) :=
    Measurable.lintegral_prod_right (omaMeasurableBump (r n))
  have hs (n : ℕ) : (∫⁻ y, g n y ∂ν) = ∫⁻ x in U, intervalRatio ν x (r n) := by
    unfold g
    rw [lintegral_lintegral_swap (f := fun y x => omaBump (r n) (y, x))
      (omaMeasurableBump (r n)).aemeasurable]
    apply lintegral_congr
    intro x
    simp_rw [omaBumpSwap (r n) _ x, omaBumpIntegral]
  have hl (y : ℝ) : U.indicator (fun _ => (1 : ℝ≥0∞)) y ≤
      liminf (fun n => g n y) atTop := by
    by_cases hy : y ∈ U
    · obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU y hy
      rw [Set.indicator_of_mem hy]
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hr.eventually (gt_mem_nhds hε)] with n hn
      have hball : closedBall y (r n) ⊆ U :=
        (Metric.closedBall_subset_ball hn).trans hsub
      change 1 ≤ ∫⁻ x, omaBump (r n) (y, x) ∂(volume.restrict U)
      rw [omaBumpIntegral, intervalRatio, Measure.restrict_apply measurableSet_closedBall,
        Set.inter_eq_left.mpr hball, Real.volume_closedBall]
      rw [ENNReal.div_self (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith [hrp n])))
        ENNReal.ofReal_ne_top]
    · simp [Set.indicator_of_notMem hy]
  calc
    ν U = ∫⁻ y, U.indicator (fun _ => (1 : ℝ≥0∞)) y ∂ν := by
      rw [lintegral_indicator_const hU.measurableSet, one_mul]
    _ ≤ ∫⁻ y, liminf (fun n => g n y) atTop ∂ν := lintegral_mono hl
    _ ≤ liminf (fun n => ∫⁻ y, g n y ∂ν) atTop := lintegral_liminf_le hg
    _ = _ := by simp_rw [hs]

private lemma omaBoundedNull (ν : Measure ℝ) [IsFiniteMeasure ν] (B : Set ℝ)
    (hB : IsOpen B) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n)
    (A : ℝ≥0∞) (hA : A < ∞)
    (hE : ∀ n, (∫⁻ x in B, intervalRatio ν x (r n) * intervalRatio ν x (r n)) ≤ A)
    (hm : ∀ n, Measurable (fun x => intervalRatio ν x (r n)))
    (s : Set ℝ) (hs : s ⊆ B) (hnull : volume s = 0) : ν s = 0 := by
  have hb (U : Set ℝ) (hU : IsOpen U) (hUB : U ⊆ B)
      (t : ℝ≥0∞) (ht : t ≠ 0) (ht' : t ≠ ∞) : ν U ≤ t * volume U + A / t := by
    refine (omaOpenBound ν U hU r hr hrp).trans ?_
    refine liminf_le_of_frequently_le ?_ (by isBoundedDefault)
    apply Filter.Eventually.frequently
    filter_upwards with n
    let f := fun x => intervalRatio ν x (r n)
    change (∫⁻ x in U, f x) ≤ _
    calc
      (∫⁻ x in U, f x) ≤ ∫⁻ x in U, t + (f x * f x) / t := by
        apply lintegral_mono
        intro x
        by_cases hx : f x ≤ t
        · exact hx.trans le_self_add
        · have hx' : f x ≤ (f x * f x) / t :=
            (ENNReal.le_div_iff_mul_le (Or.inl ht) (Or.inl ht')).2
              (by gcongr; exact le_of_not_ge hx)
          exact hx'.trans le_add_self
      _ = t * volume U + (∫⁻ x in U, f x * f x) / t := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ]
        simp only [div_eq_mul_inv]
        have hf : Measurable (fun x => f x * f x) := (hm n).mul (hm n)
        rw [lintegral_mul_const _ hf]
      _ ≤ t * volume U + A / t := by
        gcongr
        exact (lintegral_mono' (Measure.restrict_mono hUB le_rfl) le_rfl).trans (hE n)
  by_contra hn
  let ε := ENNReal.ofReal ((ν s).toReal / 3)
  have he : 0 < ε := ENNReal.ofReal_pos.mpr
    (div_pos (ENNReal.toReal_pos hn (measure_lt_top ν s).ne) (by norm_num))
  have he' : ε ≠ ∞ := ENNReal.ofReal_ne_top
  let t := A / ε + 1
  have ht : t ≠ 0 := by simp [t]
  have ht' : t ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top hA.ne he.ne', by simp⟩
  have hAt : A / t ≤ ε := by
    apply (ENNReal.div_le_iff ht ht').2
    calc
      A = (A / ε) * ε := (ENNReal.div_mul_cancel he.ne' he').symm
      _ ≤ t * ε := by gcongr; exact le_self_add
      _ = ε * t := mul_comm _ _
  have hpos : 0 < ε / t := ENNReal.div_pos he.ne' ht'
  obtain ⟨V, hVs, hV, hvol⟩ := exists_isOpen_lt_of_lt s (ε / t) (hnull ▸ hpos)
  have hsub : s ⊆ V ∩ B := fun x hx => ⟨hVs hx, hs hx⟩
  have hsmall : t * volume (V ∩ B) ≤ ε := calc
    t * volume (V ∩ B) ≤ t * (ε / t) := by
      gcongr
      exact (measure_mono Set.inter_subset_left).trans hvol.le
    _ = ε := by rw [mul_comm, ENNReal.div_mul_cancel ht ht']
  have hfinal : ν s ≤ ε + ε :=
    (measure_mono hsub).trans ((hb (V ∩ B) (hV.inter hB) Set.inter_subset_right t ht ht').trans
      (add_le_add hsmall hAt))
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨he', he'⟩) hfinal
  rw [ENNReal.toReal_add he' he'] at hh
  have heq : ε.toReal = (ν s).toReal / 3 :=
    ENNReal.toReal_ofReal (by positivity)
  rw [heq] at hh
  linarith [ENNReal.toReal_pos hn (measure_lt_top ν s).ne]

private lemma omaKernelAC {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (κ : Kernel Ω ℝ) [IsFiniteKernel κ]
    (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0)) (hrp : ∀ n, 0 < r n) (C : ℝ≥0)
    (hC : ∀ n x, (∫⁻ ω, intervalRatio (κ ω) x (r n) * intervalRatio (κ ω) x (r n) ∂P) ≤ C) :
    ∀ᵐ ω ∂P, κ ω ≪ volume := by
  let B (m : ℕ) := ball (0 : ℝ) (m : ℝ)
  let F (n : ℕ) (p : Ω × ℝ) := intervalRatio (κ p.1) p.2 (r n)
  let E (m n : ℕ) (ω : Ω) := ∫⁻ x in B m, F n (ω, x) * F n (ω, x)
  have hF (n : ℕ) : Measurable (F n) := omaMeasurableRatio κ (r n)
  have hE (m n : ℕ) : Measurable (E m n) :=
    Measurable.lintegral_prod_right' ((hF n).mul (hF n))
  have hbound (m n : ℕ) : (∫⁻ ω, E m n ω ∂P) ≤ (C : ℝ≥0∞) * volume (B m) := by
    unfold E
    rw [lintegral_lintegral_swap (f := fun ω x => F n (ω, x) * F n (ω, x))
      ((hF n).mul (hF n)).aemeasurable]
    calc
      _ ≤ ∫⁻ _ in B m, (C : ℝ≥0∞) := lintegral_mono (hC n)
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hfin (m : ℕ) : ∀ᵐ ω ∂P, liminf (fun n => E m n ω) atTop < ∞ := by
    apply ae_lt_top (Measurable.liminf (hE m))
    apply ne_of_lt
    calc
      _ ≤ liminf (fun n => ∫⁻ ω, E m n ω ∂P) atTop := lintegral_liminf_le (hE m)
      _ ≤ (C : ℝ≥0∞) * volume (B m) :=
        liminf_le_of_frequently_le (Filter.Eventually.of_forall (hbound m)).frequently
          (by isBoundedDefault)
      _ < ∞ := by simp [B, Real.volume_ball, ENNReal.mul_lt_top]
  filter_upwards [ae_all_iff.2 hfin] with ω hω
  apply Measure.AbsolutelyContinuous.mk
  intro s _ hs
  have hz (m : ℕ) : κ ω (s ∩ B m) = 0 := by
    obtain ⟨A, hA, hAt⟩ := exists_between (hω m)
    have hf : ∃ᶠ n in atTop, E m n ω < A :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hA
    obtain ⟨k, hk, hke⟩ := exists_seq_forall_of_frequently hf
    exact omaBoundedNull (κ ω) (B m) isOpen_ball (r ∘ k) (hr.comp hk)
      (fun n => hrp (k n)) A hAt (fun n => (hke n).le)
      (fun n => (hF (k n)).comp (measurable_const.prodMk measurable_id))
      _ Set.inter_subset_right (measure_mono_null Set.inter_subset_left hs)
  have hcover : s ⊆ ⋃ m, s ∩ B m := by
    intro x hx
    obtain ⟨m, hm⟩ := exists_nat_gt (dist x (0 : ℝ))
    exact Set.mem_iUnion.2 ⟨m, hx, Metric.mem_ball.2 hm⟩
  exact measure_mono_null hcover (measure_iUnion_null hz)

theorem OMA.solution : type_of% @OMA.S_mo_497566.main := by
  classical
  intro Ω _ P _ μ hμ hmean hmoment
  obtain ⟨C, hC⟩ := hmoment
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hgood⟩ := exists_seq_forall_of_frequently (hp.and hC).frequently
  have hr0 : Tendsto r atTop (𝓝 0) := hr.mono_right nhdsWithin_le_nhds
  have hmass : Measurable (fun ω => μ ω univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp hμ
  have hfinite : ∀ᵐ ω ∂P, μ ω univ < ∞ := by
    apply ae_lt_top hmass
    rw [hmean _ MeasurableSet.univ, measure_univ]
    simp
  have hcap (j : ℕ) : ∀ᵐ ω ∂P, μ ω univ ≤ (j : ℝ≥0∞) → μ ω ≪ volume := by
    let κ : Kernel Ω ℝ :=
      ⟨fun ω => if μ ω univ ≤ (j : ℝ≥0∞) then μ ω else 0,
        hμ.ite (measurableSet_le hmass measurable_const) measurable_const⟩
    let _ : IsFiniteKernel κ := by
      refine ⟨⟨(j : ℝ≥0∞), by simp, fun ω => ?_⟩⟩
      change (if μ ω univ ≤ (j : ℝ≥0∞) then μ ω else 0) univ ≤ _
      split <;> simp_all
    have hle (ω : Ω) : κ ω ≤ μ ω := by
      change (if μ ω univ ≤ (j : ℝ≥0∞) then μ ω else 0) ≤ _
      split
      · exact le_rfl
      · exact bot_le
    have hratio (ω : Ω) (x : ℝ) (n : ℕ) :
        intervalRatio (κ ω) x (r n) ≤ intervalRatio (μ ω) x (r n) := by
      unfold intervalRatio
      gcongr
      exact hle ω
    have hkC (n : ℕ) (x : ℝ) :
        (∫⁻ ω, intervalRatio (κ ω) x (r n) * intervalRatio (κ ω) x (r n) ∂P) ≤ C := by
      calc
        _ ≤ ∫⁻ ω, intervalRatio (μ ω) x (r n) * intervalRatio (μ ω) x (r n) ∂P := by
          apply lintegral_mono
          intro ω
          change intervalRatio (κ ω) x (r n) * intervalRatio (κ ω) x (r n) ≤
            intervalRatio (μ ω) x (r n) * intervalRatio (μ ω) x (r n)
          have hh := hratio ω x n
          gcongr
        _ ≤ C := (hgood n).2 x x
    filter_upwards [omaKernelAC P κ r hr0 (fun n => (hgood n).1) C hkC] with ω hω hj
    have he : κ ω = μ ω := if_pos hj
    rwa [he] at hω
  filter_upwards [hfinite, ae_all_iff.2 hcap] with ω hω hωac
  obtain ⟨j, hj⟩ := exists_nat_gt (μ ω univ).toNNReal
  have hj' : μ ω univ ≤ (j : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hω.ne]
    exact_mod_cast hj.le
  let _ : IsFiniteMeasure (μ ω) := ⟨hω⟩
  exact ⟨_, Measure.measurable_rnDeriv (μ ω) volume,
    Measure.withDensity_rnDeriv_eq (μ ω) volume (hωac j hj')⟩
