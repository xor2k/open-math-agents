import OMAStatements.S_mo_396282

open OMA.S_mo_396282
open Set Filter MeasureTheory BoxIntegral
open scoped ENNReal NNReal Topology BigOperators

namespace Mo396282

noncomputable def stairApprox : ℕ → ℝ → ℝ
  | 0 => fun x => max 0 (min 1 x)
  | n + 1 => fun x => (stairApprox n (3*x) + stairApprox n (3*x-2))/2

lemma stairApprox_mono (n : ℕ) : Monotone (stairApprox n) := by
  induction n with
  | zero => intro x y h; exact max_le_max le_rfl (min_le_min le_rfl h)
  | succ n ih =>
    intro x y h
    change (stairApprox n (3*x) + stairApprox n (3*x-2))/2 ≤
      (stairApprox n (3*y) + stairApprox n (3*y-2))/2
    have h₁ := ih (show 3*x ≤ 3*y by linarith)
    have h₂ := ih (show 3*x-2 ≤ 3*y-2 by linarith)
    linarith

lemma stairApprox_left (n : ℕ) {x : ℝ} (hx : x ≤ 0) : stairApprox n x = 0 := by
  induction n generalizing x with
  | zero => simp [stairApprox, min_eq_right (show x ≤ 1 by linarith), max_eq_left hx]
  | succ n ih =>
    simp [stairApprox, ih (show 3*x ≤ 0 by linarith), ih (show 3*x-2 ≤ 0 by linarith)]

lemma stairApprox_right (n : ℕ) {x : ℝ} (hx : 1 ≤ x) : stairApprox n x = 1 := by
  induction n generalizing x with
  | zero => norm_num [stairApprox, min_eq_left hx]
  | succ n ih =>
    norm_num [stairApprox, ih (show 1 ≤ 3*x by linarith), ih (show 1 ≤ 3*x-2 by linarith)]

lemma stairApprox_cont (n : ℕ) : Continuous (stairApprox n) := by
  induction n with
  | zero => exact continuous_const.max (continuous_const.min continuous_id)
  | succ n ih =>
    exact ((ih.comp (continuous_const.mul continuous_id)).add
      (ih.comp ((continuous_const.mul continuous_id).sub continuous_const))).div_const _

lemma stairApprox_bound (n : ℕ) (x : ℝ) : stairApprox n x ∈ Icc 0 1 := by
  constructor
  · rw [← stairApprox_left n (x := min x 0) (min_le_right ..)]
    exact stairApprox_mono n (min_le_left ..)
  · rw [← stairApprox_right n (x := max x 1) (le_max_right ..)]
    exact stairApprox_mono n (le_max_left ..)

lemma stairApprox_diff (n : ℕ) (x : ℝ) :
    |stairApprox (n+1) x - stairApprox n x| ≤ (1/2 : ℝ)^n := by
  induction n generalizing x with
  | zero =>
    have h₁ := stairApprox_bound 1 x
    have h₂ := stairApprox_bound 0 x
    rw [pow_zero, abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  | succ n ih =>
    change |(stairApprox (n+1) (3*x) + stairApprox (n+1) (3*x-2))/2 -
      (stairApprox n (3*x) + stairApprox n (3*x-2))/2| ≤ _
    rw [show (stairApprox (n+1) (3*x) + stairApprox (n+1) (3*x-2))/2 -
      (stairApprox n (3*x) + stairApprox n (3*x-2))/2 =
      ((stairApprox (n+1) (3*x) - stairApprox n (3*x)) +
       (stairApprox (n+1) (3*x-2) - stairApprox n (3*x-2)))/2 by ring,
      abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), pow_succ]
    apply (div_le_div_of_nonneg_right (abs_add_le ..) (by norm_num)).trans
    rcases le_total x (1/2) with h | h
    · rw [stairApprox_left _ (show 3*x-2 ≤ 0 by linarith),
        stairApprox_left _ (show 3*x-2 ≤ 0 by linarith), sub_self, abs_zero, add_zero]
      linarith [ih (3*x)]
    · rw [stairApprox_right _ (show 1 ≤ 3*x by linarith),
        stairApprox_right _ (show 1 ≤ 3*x by linarith), sub_self, abs_zero, zero_add]
      linarith [ih (3*x-2)]

noncomputable def stair (x : ℝ) : ℝ :=
  stairApprox 0 x + ∑' n : ℕ, (stairApprox (n+1) x - stairApprox n x)

lemma stair_tendsto : TendstoUniformly stairApprox stair atTop := by
  have hs : Summable (fun n : ℕ => (1/2 : ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ht := tendstoUniformly_tsum_nat hs
    (f := fun n x => stairApprox (n+1) x - stairApprox n x)
    (fun n x => by simpa [Real.norm_eq_abs] using stairApprox_diff n x)
  have he (n : ℕ) (x : ℝ) :
      ∑ i ∈ Finset.range n, (stairApprox (i+1) x - stairApprox i x) =
        stairApprox n x - stairApprox 0 x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  rw [Metric.tendstoUniformly_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht ε hε] with n hn
  intro x
  specialize hn x
  rw [he] at hn
  simp only [stair, Real.dist_eq] at hn ⊢
  convert hn using 2
  ring

lemma stair_cont : Continuous stair := stair_tendsto.continuous (Eventually.of_forall stairApprox_cont).frequently

lemma stair_mono : Monotone stair := by
  intro x y h
  exact le_of_tendsto_of_tendsto (stair_tendsto.tendsto_at x) (stair_tendsto.tendsto_at y)
    (Eventually.of_forall fun n => stairApprox_mono n h)

lemma stair_left {x : ℝ} (h : x ≤ 0) : stair x = 0 := by
  simp [stair, stairApprox_left _ h]

lemma stair_right {x : ℝ} (h : 1 ≤ x) : stair x = 1 := by
  simp [stair, stairApprox_right _ h]

lemma stair_bound (x : ℝ) : stair x ∈ Icc 0 1 := by
  constructor
  · rw [← stair_left (min_le_right x 0)]
    exact stair_mono (min_le_left ..)
  · rw [← stair_right (le_max_right x 1)]
    exact stair_mono (le_max_left ..)

lemma stair_step (x : ℝ) : stair x = (stair (3*x) + stair (3*x-2))/2 := by
  apply tendsto_nhds_unique (l := (atTop : Filter ℕ)) (f := fun n : ℕ => stairApprox (n+1) x)
  · exact (stair_tendsto.tendsto_at x).comp (tendsto_add_atTop_nat 1)
  · exact ((stair_tendsto.tendsto_at (3*x)).add (stair_tendsto.tendsto_at (3*x-2))).div_const 2

lemma stair_local (n : ℕ) (x : ℝ) (hx : x ∉ preCantorSet n) :
    stair =ᶠ[𝓝 x] fun _ => stair x := by
  induction n generalizing x with
  | zero =>
    change x ∉ Icc (0:ℝ) 1 at hx
    by_cases h : x < 0
    · filter_upwards [gt_mem_nhds h] with y hy
      exact (stair_left hy.le).trans (stair_left h.le).symm
    · have h' : 1 < x := by
        by_contra! hh
        exact hx ⟨le_of_not_gt h, hh⟩
      filter_upwards [lt_mem_nhds h'] with y hy
      exact (stair_right hy.le).trans (stair_right h'.le).symm
  | succ n ih =>
    have h₁ : 3*x ∉ preCantorSet n := by
      intro h
      exact hx (Or.inl ⟨3*x, h, by ring⟩)
    have h₂ : 3*x-2 ∉ preCantorSet n := by
      intro h
      exact hx (Or.inr ⟨3*x-2, h, by ring⟩)
    have c₁ : ContinuousAt (fun y : ℝ => 3*y) x := by fun_prop
    have c₂ : ContinuousAt (fun y : ℝ => 3*y-2) x := by fun_prop
    filter_upwards [c₁.eventually (ih _ h₁), c₂.eventually (ih _ h₂)] with y hy hz
    rw [stair_step y, stair_step x, hy, hz]

lemma cantor_null : volume cantorSet = 0 := by
  have ha (s : Set ℝ) : volume ((fun x : ℝ => x / 3) '' s) =
      (ENNReal.ofReal (1/3 : ℝ)) * volume s := by
    have he : (fun x : ℝ => x / 3) '' s = (fun x : ℝ => 3*x) ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [show 3*(y/3) = y by ring] using hy
      · intro hx
        exact ⟨3*x, hx, by ring⟩
    rw [he, Real.volume_preimage_mul_left (by norm_num : (3:ℝ) ≠ 0)]
    norm_num
  have hb (s : Set ℝ) : volume ((fun x : ℝ => (2+x)/3) '' s) =
      (ENNReal.ofReal (1/3 : ℝ)) * volume s := by
    have he : (fun x : ℝ => (2+x)/3) '' s =
        (fun x : ℝ => x + -(2/3)) ⁻¹' ((fun x : ℝ => x/3) '' s) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by ring⟩
      · rintro ⟨y, hy, he⟩
        exact ⟨y, hy, by linarith⟩
    rw [he, measure_preimage_add_right, ha]
  have hf : volume cantorSet ≠ ⊤ := ne_top_of_le_ne_top
    (by simp [Real.volume_Icc]) (measure_mono cantorSet_subset_unitInterval)
  have he : volume cantorSet ≤ (ENNReal.ofReal (1/3 : ℝ)) * volume cantorSet +
      (ENNReal.ofReal (1/3 : ℝ)) * volume cantorSet := by
    conv_lhs => rw [cantorSet_eq_union_halves]
    exact (measure_union_le _ _).trans (by rw [ha, hb])
  have hr := ENNReal.toReal_mono (by finiteness) he
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul] at hr
  norm_num at hr
  have hz : (volume cantorSet).toReal = 0 := by linarith [ENNReal.toReal_nonneg (a := volume cantorSet)]
  rw [← ENNReal.ofReal_toReal hf, hz, ENNReal.ofReal_zero]

lemma stair_ae : ∀ᵐ x ∂(volume : Measure ℝ), stair =ᶠ[𝓝 x] fun _ => stair x := by
  filter_upwards [show ∀ᵐ x ∂(volume : Measure ℝ), x ∉ cantorSet from
    ae_iff.mpr (by simpa using cantor_null)] with x hx
  have h : ∃ n, x ∉ preCantorSet n := by simpa [cantorSet] using hx
  obtain ⟨n, hn⟩ := h
  exact stair_local n x hn

noncomputable def cut (n : ℕ) : ℝ := (1/2)^n
noncomputable def width (n : ℕ) : ℝ := cut n - cut (n+1)
noncomputable def amp (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹
noncomputable def coord (n : ℕ) (x : ℝ) : ℝ := (x-cut (n+1))/width n
noncomputable def cell (n : ℕ) : Set ℝ := Ioo (cut (n+1)) (cut n)
noncomputable def clamp (x : ℝ) : ℝ := max 0 (min 1 x)
noncomputable def bump (n : ℕ) (x : ℝ) : ℝ :=
  amp n * (clamp (coord n x) - stair (coord n x))

lemma cut_pos (n : ℕ) : 0 < cut n := by unfold cut; positivity
lemma cut_zero : cut 0 = 1 := by simp [cut]
lemma cut_step (n : ℕ) : cut (n+1) < cut n := by
  have := cut_pos n
  unfold cut at *
  rw [pow_succ]
  linarith
lemma cut_anti : Antitone cut := antitone_nat_of_succ_le fun n => (cut_step n).le
lemma width_pos (n : ℕ) : 0 < width n := sub_pos.mpr (cut_step n)
lemma amp_pos (n : ℕ) : 0 < amp n := by unfold amp; positivity
lemma amp_tendsto : Tendsto amp atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro r
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop r] with n hn
    linarith
  exact tendsto_inv_atTop_zero.comp h
lemma cut_tendsto : Tendsto cut atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma cell_disjoint : Pairwise fun i j => Disjoint (cell i) (cell j) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · have hh := cut_anti (show i+1 ≤ j by omega)
    rw [Set.disjoint_left]
    exact fun x hx hy => (hx.1.not_ge (hy.2.le.trans hh))
  · have hh := cut_anti (show j+1 ≤ i by omega)
    rw [Set.disjoint_left]
    exact fun x hx hy => (hy.1.not_ge (hx.2.le.trans hh))

lemma cover_cut {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    ∃ n, x ∈ Icc (cut (n+1)) (cut n) := by
  classical
  have hex : ∃ n, cut (n+1) ≤ x := by
    obtain ⟨n, hn⟩ := (cut_tendsto.eventually (gt_mem_nhds hx)).exists
    exact ⟨n, (cut_step n).le.trans hn.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases h : Nat.find hex with
  | zero => simpa [cut_zero] using h1
  | succ n =>
    by_contra! hh
    have := Nat.find_min' hex hh.le
    omega

lemma bump_zero (n : ℕ) {x : ℝ} (hx : x ∉ cell n) : bump n x = 0 := by
  by_cases h : x ≤ cut (n+1)
  · have hc : coord n x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (width_pos n).le
    simp [bump, clamp, min_eq_right (hc.trans zero_le_one), max_eq_left hc, stair_left hc]
  · have h' : cut n ≤ x := by
      by_contra! hh
      exact hx ⟨lt_of_not_ge h, hh⟩
    have hc : 1 ≤ coord n x := by
      rw [coord, le_div_iff₀ (width_pos n), one_mul]
      exact sub_le_sub_right h' _
    norm_num [bump, clamp, min_eq_left hc, stair_right hc]

lemma bump_bound (n : ℕ) (x : ℝ) : |bump n x| ≤ amp n := by
  have h := stair_bound (coord n x)
  have hc : clamp (coord n x) ∈ Icc 0 1 :=
    ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  rw [bump, abs_mul, abs_of_pos (amp_pos n)]
  refine mul_le_of_le_one_right (amp_pos n).le (abs_le.mpr ⟨?_, ?_⟩)
  · linarith [h.2, hc.1]
  · linarith [h.1, hc.2]

noncomputable def F (x : ℝ) : ℝ := ∑' n, bump n x

noncomputable def f (x : ℝ) : ℝ :=
  ∑' n, (cell n).indicator (fun _ => amp n / width n) x

lemma F_eq (n : ℕ) {x : ℝ} (hx : x ∈ cell n) : F x = bump n x := by
  exact tsum_eq_single n fun j hj => bump_zero j (fun h => Set.disjoint_left.mp (cell_disjoint hj) h hx)

lemma f_eq (n : ℕ) {x : ℝ} (hx : x ∈ cell n) : f x = amp n / width n := by
  classical
  unfold f
  rw [tsum_eq_single n, indicator_of_mem hx]
  intro j hj
  exact indicator_of_notMem (fun h => Set.disjoint_left.mp (cell_disjoint hj) h hx) _

lemma F_off {x : ℝ} (hx : ∀ n, x ∉ cell n) : F x = 0 := by
  simp [F, bump_zero _ (hx _)]

lemma f_nonneg (x : ℝ) : 0 ≤ f x := by
  apply tsum_nonneg
  intro n
  by_cases h : x ∈ cell n
  · rw [indicator_of_mem h]; exact (div_pos (amp_pos n) (width_pos n)).le
  · rw [indicator_of_notMem h]

lemma F_eq_closed (n : ℕ) {x : ℝ} (hx : x ∈ Icc (cut (n+1)) (cut n)) :
    F x = bump n x := by
  by_cases h : x ∈ cell n
  · exact F_eq n h
  rw [bump_zero n h]
  apply F_off
  intro j hj
  have hnj : j ≠ n := fun he => h (he ▸ hj)
  rcases lt_or_gt_of_ne hnj with hh | hh
  · exact hj.1.not_ge (hx.2.trans (cut_anti (by omega)))
  · exact hj.2.not_ge ((cut_anti (by omega)).trans hx.1)

lemma F_cont : Continuous F := by
  classical
  let G (N : ℕ) (x : ℝ) := ∑ n ∈ Finset.range N, bump n x
  have hg (N : ℕ) : Continuous (G N) := by
    apply continuous_finsetSum
    intro n hn
    have hc : Continuous (coord n) := by unfold coord; fun_prop
    have hd : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    exact continuous_const.mul ((hd.comp hc).sub (stair_cont.comp hc))
  have ht : TendstoUniformly G F atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (amp_tendsto.eventually (gt_mem_nhds hε))
    filter_upwards [eventually_ge_atTop N] with m hm
    intro x
    by_cases h : ∃ n, x ∈ cell n
    · obtain ⟨n, hn⟩ := h
      rw [F_eq n hn]
      have ho (j : ℕ) (hj : j ≠ n) : bump j x = 0 :=
        bump_zero j fun hh => Set.disjoint_left.mp (cell_disjoint hj) hh hn
      by_cases hn' : n < m
      · have he : G m x = bump n x := Finset.sum_eq_single n (fun j _ hj => ho j hj)
          (fun hn'' => (hn'' (Finset.mem_range.mpr hn')).elim)
        simpa [he] using hε
      · have he : G m x = 0 := Finset.sum_eq_zero fun j hj =>
          ho j (by rintro rfl; exact hn' (Finset.mem_range.mp hj))
        rw [he, Real.dist_eq, sub_zero]
        exact (bump_bound n x).trans_lt (hN n (hm.trans (le_of_not_gt hn')))
    · push Not at h
      have he : G m x = 0 := Finset.sum_eq_zero fun j _ => bump_zero j (h j)
      simpa [F_off h, he] using hε
  exact ht.continuous (Eventually.of_forall hg).frequently

lemma coord_null (n : ℕ) : volume ((coord n) ⁻¹' cantorSet) = 0 := by
  have he : (coord n) ⁻¹' cantorSet =
      (fun x : ℝ => x + -cut (n+1)) ⁻¹'
        ((fun x : ℝ => (width n)⁻¹ * x) ⁻¹' cantorSet) := by
    ext x
    simp [coord, div_eq_mul_inv, sub_eq_add_neg, mul_comm]
  rw [he, measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero (width_pos n).ne'),
    cantor_null, mul_zero]

lemma F_deriv (n : ℕ) {x : ℝ} (hx : x ∈ cell n) (hC : coord n x ∉ cantorSet) :
    HasDerivAt F (f x) x := by
  have hc : ContinuousAt (coord n) x := by unfold coord; fun_prop
  obtain ⟨k, hk⟩ : ∃ k, coord n x ∉ preCantorSet k := by simpa [cantorSet] using hC
  have hn : ∀ᶠ y in 𝓝 x, y ∈ cell n := isOpen_Ioo.mem_nhds hx
  have he : F =ᶠ[𝓝 x] fun y => amp n * (coord n y - stair (coord n x)) := by
    filter_upwards [hn, hc.eventually (stair_local k _ hk)] with y hy hs
    have l : 0 ≤ coord n y := div_nonneg (sub_nonneg.mpr hy.1.le) (width_pos n).le
    have u : coord n y ≤ 1 := by
      rw [coord, div_le_iff₀ (width_pos n), one_mul]
      exact sub_le_sub_right hy.2.le _
    simp [F_eq n hy, bump, clamp, min_eq_right u, max_eq_right l, hs]
  rw [f_eq n hx]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have hd := (((hasDerivAt_id x).sub_const (cut (n+1))).div_const (width n)).sub_const
    (stair (coord n x))
  simpa [coord, div_eq_mul_inv, mul_assoc] using hd.const_mul (amp n)

lemma F_ae : ∀ᵐ x ∂(volume.restrict (Icc (0:ℝ) 1)),
    HasDerivWithinAt F (f x) (Icc 0 1) x := by
  have he : ∀ᵐ x ∂(volume : Measure ℝ), ∀ n, coord n x ∉ cantorSet :=
    ae_all_iff.mpr fun n => ae_iff.mpr (by convert coord_null n using 2; ext x; simp)
  have hp : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ insert 0 (range cut) :=
    ae_iff.mpr (by
      convert ((countable_range cut).insert 0).measure_zero (volume : Measure ℝ) using 2
      ext x
      simp only [mem_ofPred_eq, not_not])
  filter_upwards [ae_restrict_of_ae he, ae_restrict_of_ae hp,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx hq hr
  have h0 : 0 < x := lt_of_le_of_ne hr.1 (fun e => hq (Or.inl e.symm))
  obtain ⟨n, hn⟩ := cover_cut h0 hr.2
  have hcell : x ∈ cell n := ⟨lt_of_le_of_ne hn.1 (fun e => hq (Or.inr ⟨_, e⟩)),
    lt_of_le_of_ne hn.2 (fun e => hq (Or.inr ⟨_, e.symm⟩))⟩
  exact (F_deriv n hcell (hx n)).hasDerivWithinAt

lemma mono_width_sum {g : ℝ → ℝ} (hg : Monotone g)
    {a b : ℝ} {n : ℕ} (u v : Fin n → ℝ)
    (hu : ∀ i, a ≤ u i) (hv : ∀ i, v i ≤ b) (_huv : ∀ i, u i ≤ v i)
    (hd : Pairwise fun i j => Disjoint (Ioo (u i) (v i)) (Ioo (u j) (v j)))
    (_hab : a ≤ b) :
    (∑ i, ENNReal.ofReal (g (v i) - g (u i))) ≤ ENNReal.ofReal (g b - g a) := by
  classical
  have hd' : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => Ioo (g (u i)) (g (v i))) := by
    intro i _ j _ hij
    have hh := Ioo_disjoint_Ioo.mp (hd hij)
    change Disjoint (Ioo (g (u i)) (g (v i))) (Ioo (g (u j)) (g (v j)))
    rw [Ioo_disjoint_Ioo]
    rcases le_total (v i) (v j) with h | h <;>
      rcases le_total (u i) (u j) with h' | h'
    · rw [min_eq_left h, max_eq_right h'] at hh
      exact (min_le_left ..).trans ((hg hh).trans (le_max_right ..))
    · rw [min_eq_left h, max_eq_left h'] at hh
      exact (min_le_left ..).trans ((hg hh).trans (le_max_left ..))
    · rw [min_eq_right h, max_eq_right h'] at hh
      exact (min_le_right ..).trans ((hg hh).trans (le_max_right ..))
    · rw [min_eq_right h, max_eq_left h'] at hh
      exact (min_le_right ..).trans ((hg hh).trans (le_max_left ..))
  calc
    _ = volume (⋃ i ∈ (Finset.univ : Finset (Fin n)), Ioo (g (u i)) (g (v i))) := by
      rw [measure_biUnion_finset hd' (fun i _ => measurableSet_Ioo)]
      simp [Real.volume_Ioo]
    _ ≤ volume (Ioo (g a) (g b)) := by
      apply measure_mono
      intro x hx
      simp only [mem_iUnion, Finset.mem_univ, exists_const] at hx
      obtain ⟨i, hi⟩ := hx
      exact ⟨(hg (hu i)).trans_lt hi.1, hi.2.trans_le (hg (hv i))⟩
    _ = _ := Real.volume_Ioo

lemma restrict_variation {G g h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : Monotone g) (hh : Monotone h)
    (he : EqOn G (fun x => g x - h x) (Icc a b)) :
    HasBoundedRestrictedVariationOn G (Icc a b) := by
  refine ⟨Real.toNNReal ((g b - g a) + (h b - h a)), ?_⟩
  intro n u v huv
  let l (i : Fin n) : ℝ := u i
  let r (i : Fin n) : ℝ := v i
  have hl (i : Fin n) : a ≤ l i := (u i).property.1
  have hr (i : Fin n) : r i ≤ b := (v i).property.2
  have hsum (i : Fin n) :
      Metric.ediam (G '' Icc (l i) (r i)) ≤
        ENNReal.ofReal (g (r i) - g (l i)) + ENNReal.ofReal (h (r i) - h (l i)) := by
    apply Metric.ediam_le_iff.mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [he ⟨(hl i).trans hx.1, hx.2.trans (hr i)⟩,
      he ⟨(hl i).trans hy.1, hy.2.trans (hr i)⟩,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (hg (huv.1 i))) (sub_nonneg.mpr (hh (huv.1 i)))]
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    apply abs_le.mpr
    dsimp [l, r] at *
    constructor <;> linarith [hg hx.1, hg hx.2, hg hy.1, hg hy.2, hh hx.1, hh hx.2, hh hy.1, hh hy.2]
  change (∑ i, Metric.ediam (G '' Icc (l i) (r i))) ≤ _
  calc
    _ ≤ ∑ i, (ENNReal.ofReal (g (r i) - g (l i)) + ENNReal.ofReal (h (r i) - h (l i))) :=
      Finset.sum_le_sum fun i _ => hsum i
    _ ≤ _ := by
      change _ ≤ ENNReal.ofReal ((g b - g a) + (h b - h a))
      rw [Finset.sum_add_distrib,
        ENNReal.ofReal_add (sub_nonneg.mpr (hg hab)) (sub_nonneg.mpr (hh hab))]
      exact add_le_add (mono_width_sum hg l r hl hr huv.1 huv.2 hab)
        (mono_width_sum hh l r hl hr huv.1 huv.2 hab)

lemma F_vbg : IsVBGStarOn F (Icc 0 1) := by
  let pieces : ℕ → Set ℝ
    | 0 => Icc 0 0
    | n+1 => Icc (cut (n+1)) (cut n)
  refine ⟨pieces, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      cases n with
      | zero => exact ⟨hn.1, hn.2.trans zero_le_one⟩
      | succ n =>
        exact ⟨(cut_pos (n+1)).le.trans hn.1, hn.2.trans (cut_zero ▸ cut_anti (Nat.zero_le n))⟩
    · intro hx
      rcases hx.1.eq_or_lt with h | h
      · exact mem_iUnion.mpr ⟨0, by simp [pieces, ← h]⟩
      · obtain ⟨n, hn⟩ := cover_cut h hx.2
        exact mem_iUnion.mpr ⟨n+1, hn⟩
  · intro n
    cases n with
    | zero =>
      apply restrict_variation (G := F) (g := fun _ => 0) (h := fun _ => 0)
        le_rfl monotone_const monotone_const
      intro x hx
      have he : x = 0 := le_antisymm hx.2 hx.1
      subst x
      simp [F_off (fun n hn => (cut_pos (n+1)).not_gt hn.1)]
    | succ n =>
      have hm : Monotone (coord n) := by
        intro x y h
        exact div_le_div_of_nonneg_right (sub_le_sub_right h _) (width_pos n).le
      have hc : Monotone clamp := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
      apply restrict_variation (G := F) (g := fun x => amp n * clamp (coord n x))
        (h := fun x => amp n * stair (coord n x)) (cut_step n).le
      · exact fun _ _ h => mul_le_mul_of_nonneg_left (hc (hm h)) (amp_pos n).le
      · exact fun _ _ h => mul_le_mul_of_nonneg_left (stair_mono (hm h)) (amp_pos n).le
      · intro x hx
        rw [F_eq_closed n hx, bump, mul_sub]

def intervalBox (a b : ℝ) (h : a < b) : Box (Fin 1) :=
  ⟨fun _ => a, fun _ => b, fun _ => h⟩

def unitBox : Box (Fin 1) := intervalBox 0 1 zero_lt_one

noncomputable def vInt (J : Box (Fin 1)) : ℝ :=
  BoxIntegral.integral J IntegrationParams.Henstock (fun x => f (x 0)) BoxAdditiveMap.volume

lemma vInt_nn (J : Box (Fin 1)) : 0 ≤ vInt J :=
  BoxIntegral.integral_nonneg (I := J) (l := IntegrationParams.Henstock)
    (g := fun x => f (x 0)) (fun x _ => f_nonneg (x 0)) (volume : Measure (Fin 1 → ℝ))

lemma intervalBox_le {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hl : c ≤ a) (hu : b ≤ d) : intervalBox a b hab ≤ intervalBox c d hcd :=
  Box.le_iff_bounds.mpr ⟨fun _ => hl, fun _ => hu⟩

lemma vInt_split
    (h : BoxIntegral.Integrable unitBox IntegrationParams.Henstock
      (fun x => f (x 0)) BoxAdditiveMap.volume)
    {a b c : ℝ} (hab : a < b) (hbc : b < c) (ha : 0 ≤ a) (hc : c ≤ 1) :
    vInt (intervalBox a b hab) + vInt (intervalBox b c hbc) =
      vInt (intervalBox a c (hab.trans hbc)) := by
  let J := intervalBox a c (hab.trans hbc)
  have hj : J ≤ unitBox := intervalBox_le _ _ ha hc
  have hb : b ∈ Ioo (J.lower 0) (J.upper 0) := ⟨hab, hbc⟩
  have hL : J.splitLower 0 b = (↑(intervalBox a b hab) : WithBot (Box (Fin 1))) := by
    have hu : Function.update J.upper 0 b = fun _ => b := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp
    rw [Box.splitLower_def hb]
    simp only [J, intervalBox, WithBot.coe_inj, Box.mk.injEq, true_and]
    exact hu
  have hU : J.splitUpper 0 b = (↑(intervalBox b c hbc) : WithBot (Box (Fin 1))) := by
    have hl : Function.update J.lower 0 b = fun _ => b := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp
    rw [Box.splitUpper_def hb]
    simp only [J, intervalBox, WithBot.coe_inj, Box.mk.injEq, and_true]
    exact hl
  have hs := h.toBoxAdditive.map_split_add (WithTop.coe_le_coe.mpr hj) 0 b
  rw [hL, hU] at hs
  exact hs

lemma vInt_inner (n : ℕ) {a b : ℝ} (hab : a < b)
    (ha : cut (n+1) < a) (hb : b < cut n) :
    vInt (intervalBox a b hab) = (b-a) * (amp n / width n) := by
  let J := intervalBox a b hab
  have he : EqOn (fun x : Fin 1 → ℝ => f (x 0)) (fun _ => amp n / width n) (Box.Icc J) := by
    intro x hx
    have hh : J.lower ≤ x ∧ x ≤ J.upper := hx
    exact f_eq n ⟨ha.trans_le (hh.1 0), (hh.2 0).trans_lt hb⟩
  have hi := (BoxIntegral.hasIntegral_congr J IntegrationParams.Henstock he
    (fun _ _ => rfl) _).mpr
    (BoxIntegral.hasIntegral_const (I := J) (l := IntegrationParams.Henstock)
      (vol := BoxAdditiveMap.volume) (amp n / width n))
  simpa [vInt, J, BoxAdditiveMap.volume_apply, Fin.prod_univ_one, intervalBox, smul_eq_mul] using hi.integral_eq

lemma vInt_cell
    (h : BoxIntegral.Integrable unitBox IntegrationParams.Henstock
      (fun x => f (x 0)) BoxAdditiveMap.volume) (n : ℕ) :
    amp n / 2 ≤ vInt (intervalBox (cut (n+1)) (cut n) (cut_step n)) := by
  let a := cut (n+1) + width n / 4
  let b := cut (n+1) + 3 * width n / 4
  have hw := width_pos n
  have ha : cut (n+1) < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb : b < cut n := by dsimp [b]; unfold width at *; linarith
  have hc : cut n ≤ 1 := cut_zero ▸ cut_anti (Nat.zero_le n)
  have h₁ := vInt_split h ha (hab.trans hb) (cut_pos _).le hc
  have h₂ := vInt_split h hab hb ((cut_pos _).trans ha).le hc
  have hi := vInt_inner n hab ha hb
  have hval : (b-a) * (amp n / width n) = amp n / 2 := by
    dsimp [a, b]
    field_simp [hw.ne']
    ring
  rw [hval] at hi
  linarith [vInt_nn (intervalBox _ _ ha), vInt_nn (intervalBox _ _ hb)]

lemma f_not_integrable : ¬ DenjoyPerronIntegrableOn f 0 1 := by
  rintro (he | ⟨hlt, hi⟩)
  · norm_num at he
  have h : BoxIntegral.Integrable unitBox IntegrationParams.Henstock
      (fun x => f (x 0)) BoxAdditiveMap.volume := hi
  let R (n : ℕ) := intervalBox 0 (cut n) (cut_pos n)
  have hR : R 0 = unitBox := by simp [R, unitBox, cut_zero]
  have hs (n : ℕ) : (∑ i ∈ Finset.range n, amp i / 2) + vInt (R n) ≤ vInt unitBox := by
    induction n with
    | zero => simp [hR]
    | succ n ih =>
      have hc : cut n ≤ 1 := cut_zero ▸ cut_anti (Nat.zero_le n)
      have hh := vInt_split h (cut_pos (n+1)) (cut_step n) (le_refl 0) hc
      change vInt (R (n+1)) + _ = vInt (R n) at hh
      rw [Finset.sum_range_succ]
      linarith [vInt_cell h n]
  have hsum : Summable amp := by
    apply summable_of_sum_range_le (c := 2 * vInt unitBox) (fun n => (amp_pos n).le)
    intro n
    have hn := hs n
    rw [← Finset.sum_div] at hn
    linarith [vInt_nn (R n)]
  apply Real.not_summable_natCast_inv
  apply (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)⁻¹) 1).mp
  simp only [Nat.cast_add, Nat.cast_one]
  exact hsum

end Mo396282

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_396282.main) := by
  intro h
  exact Mo396282.f_not_integrable (h 0 1 zero_le_one Mo396282.f
    ⟨Mo396282.F, Mo396282.F_cont.continuousOn, Mo396282.F_vbg, Mo396282.F_ae⟩)
