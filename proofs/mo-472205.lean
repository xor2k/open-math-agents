import OMAStatements.S_mo_472205

open Filter MeasureTheory Set Topology
open scoped BigOperators
open OMA.S_mo_472205

namespace Mo472205

noncomputable section

private abbrev μ : Measure ℝ := volume.restrict (Ioc 0 1)
private def W := Lp ℝ 1 μ

private noncomputable instance : AddCommGroup W := inferInstanceAs (AddCommGroup (Lp ℝ 1 μ))
private noncomputable instance : Module ℝ W := inferInstanceAs (Module ℝ (Lp ℝ 1 μ))

private def rep (f : W) : Lp ℝ 1 μ := f

private def trunc (x : ℝ) : ℝ := min ‖x‖ 1

private lemma trunc_nonneg (x : ℝ) : 0 ≤ trunc x := le_min (norm_nonneg _) zero_le_one

private lemma trunc_add (x y : ℝ) : trunc (x + y) ≤ trunc x + trunc y := by
  by_cases hx : ‖x‖ ≤ 1
  · by_cases hy : ‖y‖ ≤ 1
    · simpa only [trunc, min_eq_left hx, min_eq_left hy] using
        (min_le_left ‖x + y‖ 1).trans (norm_add_le x y)
    · rw [show trunc y = 1 from min_eq_right (le_of_not_ge hy)]
      exact (min_le_right _ _).trans (le_add_of_nonneg_left (trunc_nonneg _))
  · rw [show trunc x = 1 from min_eq_right (le_of_not_ge hx)]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right (trunc_nonneg _))

/-- The truncated integral gives the convergence-in-measure metric on `L¹(0,1]`. -/
private noncomputable def q (f : W) : ℝ := ∫ x, trunc (rep f x) ∂μ

private lemma integrable_trunc (f : W) :
    Integrable (fun x ↦ trunc (rep f x)) μ := by
  have hf := (memLp_one_iff_integrable.mp (Lp.memLp (f : Lp ℝ 1 μ))).norm
  exact hf.mono' ((continuous_id.min continuous_const).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (trunc_nonneg _)]
      exact min_le_left _ _)

private lemma q_nonneg (f : W) : 0 ≤ q f := integral_nonneg fun _ ↦ trunc_nonneg _

private lemma q_zero : q 0 = 0 := by
  unfold q
  rw [← integral_zero ℝ]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero ℝ (1 : ENNReal) μ] with x hx
  change trunc ((0 : Lp ℝ 1 μ) x) = 0
  exact (congrArg trunc hx).trans (by simp [trunc])

private lemma eq_zero_of_q (f : W) (hf : q f = 0) : f = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have h := (integral_eq_zero_iff_of_nonneg (fun _ ↦ trunc_nonneg _) (integrable_trunc f)).mp hf
  filter_upwards [h] with x hx
  change trunc (rep f x) = 0 at hx
  by_contra hn
  have := lt_min (norm_pos_iff.mpr hn) (zero_lt_one : (0 : ℝ) < 1)
  exact this.ne' hx

private lemma q_add (f g : W) : q (f + g) ≤ q f + q g := by
  unfold q
  rw [← integral_add (integrable_trunc f) (integrable_trunc g)]
  apply integral_mono_ae (integrable_trunc (f + g)) ((integrable_trunc f).add (integrable_trunc g))
  filter_upwards [Lp.coeFn_add (f : Lp ℝ 1 μ) (g : Lp ℝ 1 μ)] with x hx
  change rep (f + g) x = rep f x + rep g x at hx
  rw [hx]
  exact trunc_add _ _

private lemma q_neg (f : W) : q (-f) = q f := by
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_neg (f : Lp ℝ 1 μ)] with x hx
  change rep (-f) x = -rep f x at hx
  simp [trunc, hx]

private lemma q_smul (a : ℝ) (f : W) : q (a • f) ≤ max ‖a‖ 1 * q f := by
  unfold q
  rw [← integral_const_mul]
  apply integral_mono_ae (integrable_trunc (a • f)) ((integrable_trunc f).const_mul _)
  filter_upwards [Lp.coeFn_smul a (f : Lp ℝ 1 μ)] with x hx
  change rep (a • f) x = a • rep f x at hx
  rw [hx]
  simp only [trunc, norm_smul]
  by_cases h : ‖rep f x‖ ≤ 1
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [min_eq_right (le_of_not_ge h), mul_one]
    exact (min_le_right _ _).trans (le_max_right _ _)

private lemma q_smul_le (a : ℝ) (f : W) :
    q (a • f) ≤ ‖a‖ * (∫ x, ‖rep f x‖ ∂μ) := by
  unfold q
  rw [← integral_const_mul]
  apply integral_mono_ae (integrable_trunc (a • f))
    ((memLp_one_iff_integrable.mp (Lp.memLp (f : Lp ℝ 1 μ))).norm.const_mul _)
  filter_upwards [Lp.coeFn_smul a (f : Lp ℝ 1 μ)] with x hx
  change rep (a • f) x = a • rep f x at hx
  rw [hx, ← norm_smul]
  exact min_le_left _ _

private noncomputable instance : MetricSpace W where
  dist f g := q (f - g)
  dist_self f := by simp [q_zero]
  dist_comm f g := by rw [← neg_sub, q_neg]
  dist_triangle f g h := by simpa only [sub_add_sub_cancel] using q_add (f - g) (g - h)
  eq_of_dist_eq_zero h := sub_eq_zero.mp (eq_zero_of_q _ h)

private lemma dist_eq_q (f g : W) : dist f g = q (f - g) := rfl

private instance : IsTopologicalAddGroup W where
  continuous_add := by
    refine LipschitzWith.continuous (K := 2) ?_
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_q, Prod.dist_eq, show x.1 + x.2 - (y.1 + y.2) =
      (x.1 - y.1) + (x.2 - y.2) by abel]
    calc
      _ ≤ dist x.1 y.1 + dist x.2 y.2 := q_add _ _
      _ ≤ _ := by
        norm_num
        linarith [le_max_left (dist x.1 y.1) (dist x.2 y.2),
          le_max_right (dist x.1 y.1) (dist x.2 y.2)]
  continuous_neg := by
    refine Isometry.continuous (Isometry.of_dist_eq fun f g ↦ ?_)
    rw [dist_eq_q, dist_eq_q, neg_sub_neg, ← neg_sub f g, q_neg]

private lemma tendsto_zero_of_q_le {A : Type*} {l : Filter A} {f : A → W} {g : A → ℝ}
    (h : ∀ᶠ x in l, q (f x) ≤ g x) (hg : Tendsto g l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h, hg.eventually_lt_const hε] with x hx hxe
  simpa only [dist_eq_q, sub_zero] using hx.trans_lt hxe

private lemma tendsto_q_zero : Tendsto q (𝓝 (0 : W)) (𝓝 0) := by
  simpa only [dist_eq_q, sub_zero, q_zero, id_eq] using
    (continuous_id.dist continuous_const : Continuous fun f : W ↦ dist f 0).continuousAt
      (x := (0 : W)) |>.tendsto

private instance : ContinuousSMul ℝ W := by
  refine ContinuousSMul.of_nhds_zero ?_ ?_ ?_
  · rw [← nhds_prod_eq]
    refine tendsto_zero_of_q_le ?_ (tendsto_q_zero.comp continuous_snd.continuousAt)
    have h : ∀ᶠ p : ℝ × W in 𝓝 0, ‖p.1‖ < 1 := by
      have h' : Tendsto (fun p : ℝ × W ↦ ‖p.1‖) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_fst.norm.continuousAt (x := (0 : ℝ × W))).tendsto
      exact h'.eventually_lt_const zero_lt_one
    filter_upwards [h] with p hp
    simpa only [Function.comp_apply, max_eq_right hp.le, one_mul] using q_smul p.1 p.2
  · intro f
    refine tendsto_zero_of_q_le (Eventually.of_forall fun a ↦ q_smul_le a f) ?_
    have hc : Continuous (fun a : ℝ ↦ ‖a‖ * (∫ x, ‖rep f x‖ ∂μ)) :=
      continuous_norm.mul continuous_const
    simpa only [norm_zero, zero_mul] using (hc.continuousAt (x := 0)).tendsto
  · intro a
    refine tendsto_zero_of_q_le (Eventually.of_forall fun f ↦ q_smul a f) ?_
    simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_q_zero

private lemma q_le_one (f : W) : q f ≤ 1 := by
  calc
    q f ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ :=
      integral_mono (integrable_trunc f) (integrable_const _) (fun _ ↦ min_le_right _ _)
    _ = 1 := by simp

private abbrev V := ℕ →₀ ℝ

private noncomputable instance : TopologicalSpace V :=
  TopologicalSpace.induced (Finsupp.lcoeFun (R := ℝ) : V →ₗ[ℝ] (ℕ → ℝ)) inferInstance

private instance : IsTopologicalAddGroup V :=
  topologicalAddGroup_induced (Finsupp.lcoeFun (R := ℝ) : V →ₗ[ℝ] (ℕ → ℝ))

private instance : ContinuousSMul ℝ V :=
  continuousSMul_induced (Finsupp.lcoeFun (R := ℝ) : V →ₗ[ℝ] (ℕ → ℝ))

private instance : LocallyConvexSpace ℝ V :=
  LocallyConvexSpace.induced (Finsupp.lcoeFun (R := ℝ) : V →ₗ[ℝ] (ℕ → ℝ))

/-- The geometric bound controls finite tails of every linear combination, uniformly in its
coefficients. The finitely many remaining coordinates have their usual real topology. -/
private def Source := {v : ℕ → W // ∀ n : ℕ, ∀ a : ℝ, q (a • v n) ≤ (1 / 2 : ℝ) ^ n}

private def T (v : Source) : V →ₗ[ℝ] W := Finsupp.linearCombination ℝ v.1

private lemma q_sum {ι : Type*} (s : Finset ι) (f : ι → W) :
    q (∑ i ∈ s, f i) ≤ ∑ i ∈ s, q (f i) :=
  Finset.le_sum_of_subadditive q q_zero.le q_add s f

private lemma continuous_T (v : Source) : Continuous (T v) := by
  refine continuous_of_tendsto_nhds_zero (T v) ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  obtain ⟨K, hK⟩ := hs.vanishing (Iio_mem_nhds (half_pos hε))
  let D (i : ℕ) : ℝ := ∫ x, ‖rep (v.1 i) x‖ ∂μ
  let head (c : V) : ℝ := ∑ i ∈ K, ‖c i‖ * D i
  have hcoe : Continuous (Finsupp.lcoeFun (R := ℝ) : V →ₗ[ℝ] (ℕ → ℝ)) :=
    continuous_induced_dom
  have hc : Continuous head := continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp hcoe).norm.mul continuous_const
  have hh : Tendsto head (𝓝 0) (𝓝 0) := by
    simpa [head] using (hc.continuousAt (x := 0)).tendsto
  filter_upwards [hh.eventually_lt_const (half_pos hε)] with c hc
  rw [dist_eq_q, sub_zero, T, Finsupp.linearCombination_apply]
  apply (q_sum _ _).trans_lt
  rw [← Finset.sum_filter_add_sum_filter_not c.support (· ∈ K)]
  have hhead : (∑ i ∈ c.support with i ∈ K, q (c i • v.1 i)) ≤ head c := by
    refine (Finset.sum_le_sum (fun i _ ↦ q_smul_le (c i) (v.1 i))).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun i _ _ ↦ mul_nonneg (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))
  have htail : (∑ i ∈ c.support with i ∉ K, q (c i • v.1 i)) < ε / 2 :=
    (Finset.sum_le_sum fun i _ ↦ v.2 i (c i)).trans_lt
      (hK _ (Finset.disjoint_left.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2))
  linarith

private lemma span_ranges : (⨆ v, LinearMap.range (T v)) = ⊤ := by
  classical
  refine top_unique fun w _ ↦ ?_
  let v : Source := ⟨Pi.single 0 w, fun n a ↦ by
    by_cases hn : n = 0
    · subst n
      simpa only [Pi.single_eq_same, pow_zero] using q_le_one (a • w)
    · rw [Pi.single_eq_of_ne hn, smul_zero, q_zero]
      positivity⟩
  apply (le_iSup (fun v ↦ LinearMap.range (T v)) v)
  exact ⟨Finsupp.single 0 1, by simp [T, v]⟩

private lemma single_tendsto :
    Tendsto (fun n : ℕ ↦ Finsupp.single n (1 : ℝ)) atTop (𝓝 (0 : V)) := by
  have hi : IsInducing (Finsupp.lcoeFun (R := ℝ) : V →ₗ[ℝ] (ℕ → ℝ)) := ⟨rfl⟩
  rw [hi.tendsto_nhds_iff, tendsto_pi_nhds]
  intro i
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ne_atTop i] with n hn
  simp [Ne.symm hn]

private def interval (a b : ℝ) : W :=
  indicatorConstLp 1 (μ := μ) (measurableSet_Ioc (a := a) (b := b)) (by finiteness) (1 : ℝ)

private lemma rep_interval (a b : ℝ) :
    rep (interval a b) =ᵐ[μ] (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) := by
  unfold rep interval
  exact indicatorConstLp_coeFn

private lemma interval_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    interval a b + interval b c = interval a c := by
  change _ + _ = (indicatorConstLp _ _ _ _ : Lp ℝ 1 μ)
  unfold interval
  have h := indicatorConstLp_disjoint_union (p := 1) (μ := μ)
    (measurableSet_Ioc (a := a) (b := b)) (measurableSet_Ioc (a := b) (b := c))
    (by finiteness) (by finiteness) (Ioc_disjoint_Ioc_of_le le_rfl) (1 : ℝ)
  rw [← h]
  congr 1
  exact Ioc_union_Ioc_eq_Ioc hab hbc

private lemma interval_sum (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    (∑ j ∈ Finset.range m, interval (j * r) ((j + 1) * r)) = interval 0 (m * r) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
    change (0 : Lp ℝ 1 μ) = rep (interval 0 0)
    symm
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [rep_interval 0 0] with x hx
    simpa using hx
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    exact interval_add (mul_nonneg (Nat.cast_nonneg _) hr)
      (mul_le_mul_of_nonneg_right (by linarith) hr)

private lemma q_smul_interval (a b c : ℝ) (hab : a ≤ b) :
    q (c • interval a b) ≤ b - a := by
  calc
    q (c • interval a b) ≤ ∫ x, (Ioc a b).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
      apply integral_mono_ae (integrable_trunc _) ((integrable_const _).indicator measurableSet_Ioc)
      filter_upwards [rep_interval a b, Lp.coeFn_smul c (rep (interval a b))] with x hx hs
      change trunc (rep (c • interval a b) x) ≤ _
      change rep (c • interval a b) x = c • rep (interval a b) x at hs
      rw [hs, hx]
      by_cases hm : x ∈ Ioc a b
      · rw [indicator_of_mem hm]
        exact min_le_right _ _
      · simp [indicator_of_notMem hm, trunc]
    _ = μ.real (Ioc a b) := integral_indicator_one measurableSet_Ioc
    _ ≤ volume.real (Ioc a b) := by
      rw [measureReal_restrict_apply measurableSet_Ioc]
      exact measureReal_mono inter_subset_left (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    _ = b - a := by rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma interval_ne_zero : interval 0 1 ≠ 0 := by
  have h : ‖rep (interval 0 1)‖ = 1 := by
    unfold rep interval
    rw [norm_indicatorConstLp (by simp) (by simp)]
    simp [measureReal_def, μ, Measure.restrict_apply, Real.volume_Ioc]
  intro hz
  rw [hz] at h
  change ‖(0 : Lp ℝ 1 μ)‖ = 1 at h
  norm_num at h

/-- A dyadic partition has a cell whose indicator, scaled by the number of cells,
has seminorm at least that of the indicator of the full interval. -/
private lemma large_cell (p : Seminorm ℝ W) (n : ℕ) :
    ∃ f : W, p (interval 0 1) ≤ p f ∧ ∀ a : ℝ, q (a • f) ≤ (1 / 2 : ℝ) ^ n := by
  let N : ℕ := 2 ^ n
  let r : ℝ := (1 / 2 : ℝ) ^ n
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hNr : (N : ℝ) * r = 1 := by
    dsimp [N, r]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  let cell (j : ℕ) : W := interval (j * r) ((j + 1) * r)
  have hsum : (∑ j ∈ Finset.range N, cell j) = interval 0 1 := by
    rw [show (∑ j ∈ Finset.range N, cell j) = interval 0 (N * r) from interval_sum r hr N, hNr]
  have hle : (∑ _j ∈ Finset.range N, p (interval 0 1) / (N : ℝ)) ≤
      ∑ j ∈ Finset.range N, p (cell j) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN.ne']
    rw [← hsum]
    exact Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_range_iff.mpr (by exact_mod_cast hN.ne')) hle
  refine ⟨(N : ℝ) • cell j, ?_, ?_⟩
  · rw [SeminormClass.map_smul_eq_mul, Real.norm_of_nonneg hN.le, mul_comm]
    exact (div_le_iff₀ hN).mp hj
  · intro a
    rw [smul_smul]
    have hb : (j : ℝ) * r ≤ (j + 1) * r :=
      mul_le_mul_of_nonneg_right (by linarith) hr
    calc
      _ ≤ (j + 1) * r - j * r := q_smul_interval _ _ _ hb
      _ = r := by ring

private lemma seminorm_vanishes (p : Seminorm ℝ W) (hp : ∀ v : Source, Continuous (p ∘ T v)) :
    p (interval 0 1) = 0 := by
  classical
  choose v hv hq using large_cell p
  let s : Source := ⟨v, hq⟩
  have h : Tendsto (fun n ↦ p (v n)) atTop (𝓝 0) := by
    simpa [T, s, Function.comp_def] using (hp s).continuousAt.tendsto.comp single_tendsto
  by_contra hn
  have hpos : 0 < p (interval 0 1) := lt_of_le_of_ne (apply_nonneg p _) (Ne.symm hn)
  obtain ⟨n, hn'⟩ := (h.eventually_lt_const hpos).exists
  exact (not_lt_of_ge (hv n)) hn'

private lemma hausdorff_tvs : @T2Space W (colimTVS T) :=
  t2Space_antitone (sInf_le ⟨inferInstance, inferInstance, continuous_T⟩)
    (inferInstance : T2Space W)

private lemma not_hausdorff_lcs : ¬ @T2Space W (colimLCS T) := by
  let : TopologicalSpace W := colimLCS T
  intro h
  let : T2Space W := h
  let : IsTopologicalAddGroup W := topologicalAddGroup_sInf fun _ ht ↦ ht.1
  let : ContinuousSMul ℝ W := continuousSMul_sInf fun _ ht ↦ ht.2.1
  let : LocallyConvexSpace ℝ W := LocallyConvexSpace.sInf fun _ ht ↦ ht.2.2.1
  have hT (v : Source) : Continuous (T v) :=
    continuous_sInf_rng.mpr fun _ ht ↦ ht.2.2.2 v
  obtain ⟨i, hi⟩ := (with_gaugeSeminormFamily (𝕜 := ℝ) (E := W)).separating_of_T1 _ interval_ne_zero
  exact hi (seminorm_vanishes _ fun v ↦
    ((with_gaugeSeminormFamily (𝕜 := ℝ) (E := W)).continuous_seminorm i).comp (hT v))

end

end Mo472205

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472205.main) := by
  intro h
  exact Mo472205.not_hausdorff_lcs
    (h _ (fun _ ↦ Mo472205.V) _ Mo472205.T Mo472205.span_ranges Mo472205.hausdorff_tvs)
