import OMAReductions.R_mo_424953_R1_H3_R1

-- Step mo-424953.R1.H3.R1.H1: classification of compact connected topological 1-manifolds
-- Credit: @ordinarybob

namespace MO424953H1

open Set Topology Filter

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-- An open arc in `M` is an open embedding of `ℝ` into `M`. -/
private structure Arc (M : Type*) [TopologicalSpace M] where
  f : ℝ → M
  openEmb : IsOpenEmbedding f

private def Arc.flip {M : Type*} [TopologicalSpace M] (A : Arc M) : Arc M where
  f := fun t => A.f (-t)
  openEmb := A.openEmb.comp (Homeomorph.neg ℝ).isOpenEmbedding

private lemma Arc.range_flip {M : Type*} [TopologicalSpace M] (A : Arc M) :
    Set.range A.flip.f = Set.range A.f := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨-t, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨-t, by simp [Arc.flip]⟩

/-! ### Part 1: Extracting an open arc around every point of a 1-manifold -/

private noncomputable def e1HomeoReal : E1 ≃ₜ ℝ where
  toFun v := v 0
  invFun t := WithLp.toLp 2 (fun _ => t)
  left_inv v := by
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rfl
  right_inv _ := rfl
  continuous_toFun := PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
    (continuous_pi fun _ => continuous_id)

private noncomputable def realToIoo (c r : ℝ) (hr : 0 < r) : ℝ ≃ₜ Set.Ioo (c - r) (c + r) where
  toFun t := ⟨c + r * t / (1 + |t|), by
    have hden : 0 < 1 + |t| := by positivity
    have hlt : |r * t / (1 + |t|)| < r := by
      rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hden, div_lt_iff₀ hden]
      nlinarith [abs_nonneg t]
    rw [abs_lt] at hlt
    exact ⟨by linarith, by linarith⟩⟩
  invFun y := (y.1 - c) / (r - |y.1 - c|)
  left_inv t := by
    have hden : 0 < 1 + |t| := by positivity
    have habs : |r * t / (1 + |t|)| = r * |t| / (1 + |t|) := by
      rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hden]
    simp only [add_sub_cancel_left, habs]
    have hsub : r - r * |t| / (1 + |t|) = r / (1 + |t|) := by
      field_simp [hden.ne']
      ring
    rw [hsub]
    field_simp [hr.ne', hden.ne']
  right_inv y := by
    apply Subtype.ext
    have hy := y.2
    have hlt : |y.1 - c| < r := by
      rw [abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hsub : 0 < r - |y.1 - c| := by linarith
    have habs : |(y.1 - c) / (r - |y.1 - c|)| = |y.1 - c| / (r - |y.1 - c|) := by
      rw [abs_div, abs_of_pos hsub]
    dsimp only
    rw [habs]
    have hadd : 1 + |y.1 - c| / (r - |y.1 - c|) = r / (r - |y.1 - c|) := by
      field_simp [hsub.ne']
      ring
    rw [hadd]
    field_simp [hr.ne', hsub.ne']
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_const.add ?_
    refine (continuous_const.mul continuous_id).div (continuous_const.add continuous_abs) ?_
    intro t
    have : 0 ≤ |t| := abs_nonneg t
    linarith
  continuous_invFun := by
    refine (continuous_subtype_val.sub continuous_const).div
      (continuous_const.sub (continuous_subtype_val.sub continuous_const).abs) ?_
    rintro ⟨y, hy1, hy2⟩
    have hlt : |y - c| < r := by rw [abs_lt]; exact ⟨by linarith, by linarith⟩
    linarith

private lemma exists_arc_mem {M : Type*} [TopologicalSpace M] [ChartedSpace E1 M] (x : M) :
    ∃ A : Arc M, x ∈ Set.range A.f := by
  let e := chartAt E1 x
  let c : ℝ := e1HomeoReal (e x)
  have hmem_t : c ∈ e1HomeoReal.symm ⁻¹' e.target := by
    change e1HomeoReal.symm (e1HomeoReal (e x)) ∈ e.target
    rw [e1HomeoReal.symm_apply_apply]
    exact e.map_source (mem_chart_source E1 x)
  have hopen_t : IsOpen (e1HomeoReal.symm ⁻¹' e.target) :=
    e.open_target.preimage e1HomeoReal.symm.continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_t c hmem_t
  have hsub : Set.Ioo (c - r) (c + r) ⊆ e1HomeoReal.symm ⁻¹' e.target := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  let σ := realToIoo c r hr
  let g_real : ℝ → E1 := fun t => e1HomeoReal.symm (σ t).1
  have hg_emb : IsOpenEmbedding g_real :=
    e1HomeoReal.symm.isOpenEmbedding.comp (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp σ.isOpenEmbedding)
  have hg_mem : ∀ t : ℝ, g_real t ∈ e.target := fun t => hsub (σ t).2
  let g_tgt : ℝ → e.target := fun t => ⟨g_real t, hg_mem t⟩
  have hg_tgt_emb : IsOpenEmbedding g_tgt := by
    refine ⟨?_, ?_⟩
    · rw [isEmbedding_iff]
      refine ⟨?_, fun t₁ t₂ h => hg_emb.injective (congrArg Subtype.val h)⟩
      exact IsInducing.of_comp (hg_emb.continuous.subtype_mk hg_mem)
        continuous_subtype_val hg_emb.isInducing
    · have hEq : Subtype.val ⁻¹' Set.range g_real = Set.range g_tgt := by
        ext ⟨y, hy⟩
        simp only [mem_preimage, mem_range, g_tgt, Subtype.mk.injEq]
      rw [← hEq]
      exact hg_emb.isOpen_range.preimage continuous_subtype_val
  let f : ℝ → M := fun t => e.symm (g_real t)
  have hf_eq : f = Subtype.val ∘ e.toHomeomorphSourceTarget.symm ∘ g_tgt := by
    funext t
    rfl
  have hf_emb : IsOpenEmbedding f := by
    rw [hf_eq]
    exact e.open_source.isOpenEmbedding_subtypeVal.comp
      (e.toHomeomorphSourceTarget.symm.isOpenEmbedding.comp hg_tgt_emb)
  refine ⟨⟨f, hf_emb⟩, 0, ?_⟩
  change e.symm (e1HomeoReal.symm (c + r * 0 / (1 + |(0 : ℝ)|))) = x
  simp only [mul_zero, zero_div, add_zero, c, e1HomeoReal.symm_apply_apply]
  exact e.left_inv (mem_chart_source E1 x)

/-! ### Part 2: 1D real analysis helpers (strict monotonicity and ray limits) -/

private lemma strictMono_or_strictAnti_on_ordConnected {I : Set ℝ} (hI : I.OrdConnected)
    {h : ℝ → ℝ} (hc : ContinuousOn h I) (hinj : Set.InjOn h I) :
    StrictMonoOn h I ∨ StrictAntiOn h I := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnm, hna⟩ := hnot
  unfold StrictMonoOn at hnm
  unfold StrictAntiOn at hna
  push Not at hnm hna
  obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁, hle₁⟩ := hnm
  obtain ⟨x₂, hx₂, y₂, hy₂, hxy₂, hle₂⟩ := hna
  have hlt₁ : h y₁ < h x₁ := lt_of_le_of_ne hle₁ fun he => (ne_of_lt hxy₁) (hinj hx₁ hy₁ he.symm)
  have hlt₂ : h x₂ < h y₂ := lt_of_le_of_ne hle₂ fun he => (ne_of_lt hxy₂) (hinj hx₂ hy₂ he)
  let px (t : ℝ) : ℝ := (1 - t) * x₁ + t * x₂
  let py (t : ℝ) : ℝ := (1 - t) * y₁ + t * y₂
  let φ (t : ℝ) : ℝ := h (px t) - h (py t)
  have hpx_mem : ∀ t ∈ Icc (0 : ℝ) 1, px t ∈ I := by
    intro t ⟨ht0, ht1⟩
    rcases le_total x₁ x₂ with h12 | h21
    · exact hI.out hx₁ hx₂ ⟨by dsimp [px]; nlinarith, by dsimp [px]; nlinarith⟩
    · exact hI.out hx₂ hx₁ ⟨by dsimp [px]; nlinarith, by dsimp [px]; nlinarith⟩
  have hpy_mem : ∀ t ∈ Icc (0 : ℝ) 1, py t ∈ I := by
    intro t ⟨ht0, ht1⟩
    rcases le_total y₁ y₂ with h12 | h21
    · exact hI.out hy₁ hy₂ ⟨by dsimp [py]; nlinarith, by dsimp [py]; nlinarith⟩
    · exact hI.out hy₂ hy₁ ⟨by dsimp [py]; nlinarith, by dsimp [py]; nlinarith⟩
  have hφ_cont : ContinuousOn φ (Icc 0 1) := by
    have hpx_c : Continuous px := by dsimp [px]; fun_prop
    have hpy_c : Continuous py := by dsimp [py]; fun_prop
    exact (hc.comp hpx_c.continuousOn hpx_mem).sub (hc.comp hpy_c.continuousOn hpy_mem)
  have hφ0 : 0 < φ 0 := by simp [φ, px, py]; linarith
  have hφ1 : φ 1 < 0 := by simp [φ, px, py]; linarith
  obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hφ_cont
    ⟨hφ1.le, hφ0.le⟩
  have hlt_p : px t < py t := by
    obtain ⟨ht0, ht1⟩ := ht
    dsimp [px, py]
    by_cases h0 : t = 0
    · subst h0; linarith
    · nlinarith [lt_of_le_of_ne ht0 (Ne.symm h0)]
  have heq : h (px t) = h (py t) := sub_eq_zero.mp hφt
  exact (ne_of_lt hlt_p) (hinj (hpx_mem t ht) (hpy_mem t ht) heq)

private lemma tendsto_sInf_of_strictMonoOn_right {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hm : StrictMonoOn h (Ioo a b)) (hbdd : BddBelow (h '' Ioo a b)) :
    Tendsto h (𝓝[>] a) (𝓝 (sInf (h '' Ioo a b))) := by
  set L := sInf (h '' Ioo a b)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hne : (h '' Ioo a b).Nonempty := ⟨h ((a + b) / 2), (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (by linarith : L < L + ε)
  filter_upwards [Ioo_mem_nhdsGT ht₀.1] with t ht
  have ht_ab : t ∈ Ioo a b := ⟨ht.1, ht.2.trans ht₀.2⟩
  have hL_le : L ≤ h t := csInf_le hbdd ⟨t, ht_ab, rfl⟩
  have h_lt : h t < h t₀ := hm ht_ab ht₀ ht.2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_sSup_of_strictMonoOn_left {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hm : StrictMonoOn h (Ioo a b)) (hbdd : BddAbove (h '' Ioo a b)) :
    Tendsto h (𝓝[<] b) (𝓝 (sSup (h '' Ioo a b))) := by
  set L := sSup (h '' Ioo a b)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hne : (h '' Ioo a b).Nonempty := ⟨h ((a + b) / 2), (a + b) / 2, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne (by linarith : L - ε < L)
  filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
  have ht_ab : t ∈ Ioo a b := ⟨ht₀.1.trans ht.1, ht.2⟩
  have h_leL : h t ≤ L := le_csSup hbdd ⟨t, ht_ab, rfl⟩
  have h_gt : h t₀ < h t := hm ht₀ ht_ab ht.1
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_sInf_of_strictMonoOn_Ioi {a : ℝ} {h : ℝ → ℝ}
    (hm : StrictMonoOn h (Ioi a)) (hbdd : BddBelow (h '' Ioi a)) :
    Tendsto h (𝓝[>] a) (𝓝 (sInf (h '' Ioi a))) := by
  set L := sInf (h '' Ioi a)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hne : (h '' Ioi a).Nonempty := ⟨h (a + 1), a + 1, mem_Ioi.mpr (by linarith), rfl⟩
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (by linarith : L < L + ε)
  filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
  have hL_le : L ≤ h t := csInf_le hbdd ⟨t, ht.1, rfl⟩
  have h_lt : h t < h t₀ := hm ht.1 ht₀ ht.2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_sSup_of_strictAntiOn_Ioi {a : ℝ} {h : ℝ → ℝ}
    (ha : StrictAntiOn h (Ioi a)) (hbdd : BddAbove (h '' Ioi a)) :
    Tendsto h (𝓝[>] a) (𝓝 (sSup (h '' Ioi a))) := by
  set L := sSup (h '' Ioi a)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hne : (h '' Ioi a).Nonempty := ⟨h (a + 1), a + 1, mem_Ioi.mpr (by linarith), rfl⟩
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne (by linarith : L - ε < L)
  filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
  have h_leL : h t ≤ L := le_csSup hbdd ⟨t, ht.1, rfl⟩
  have h_gt : h t₀ < h t := ha ht.1 ht₀ ht.2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_sInf_of_strictAntiOn_Iio {b : ℝ} {h : ℝ → ℝ}
    (ha : StrictAntiOn h (Iio b)) (hbdd : BddBelow (h '' Iio b)) :
    Tendsto h (𝓝[<] b) (𝓝 (sInf (h '' Iio b))) := by
  set L := sInf (h '' Iio b)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hne : (h '' Iio b).Nonempty := ⟨h (b - 1), b - 1, mem_Iio.mpr (by linarith), rfl⟩
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (by linarith : L < L + ε)
  filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht
  have hL_le : L ≤ h t := csInf_le hbdd ⟨t, ht.2, rfl⟩
  have h_lt : h t < h t₀ := ha ht₀ ht.2 ht.1
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma image_Ioi_eq_Iio {a : ℝ} {h : ℝ → ℝ}
    (hc : ContinuousOn h (Ioi a)) (hm : StrictMonoOn h (Ioi a))
    (hnb : ¬ BddBelow (h '' Ioi a)) (hba : BddAbove (h '' Ioi a)) :
    h '' Ioi a = Iio (sSup (h '' Ioi a)) := by
  set d := sSup (h '' Ioi a)
  have hne : (h '' Ioi a).Nonempty := ⟨h (a + 1), a + 1, mem_Ioi.mpr (by linarith), rfl⟩
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hlt : h t < h (t + 1) := hm ht (by change a < t + 1; linarith [mem_Ioi.mp ht]) (by linarith)
    exact lt_of_lt_of_le hlt (le_csSup hba ⟨t + 1, by change a < t + 1; linarith [mem_Ioi.mp ht], rfl⟩)
  · intro hy
    obtain ⟨_, ⟨u, hu, rfl⟩, hyu⟩ := exists_lt_of_lt_csSup hne hy
    have hnot : ¬ ∀ z ∈ h '' Ioi a, y ≤ z := fun hle => hnb ⟨y, hle⟩
    push Not at hnot
    obtain ⟨_, ⟨v, hv, rfl⟩, hvy⟩ := hnot
    have hvu : v < u := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · linarith
      · have := hm hu hv hlt; linarith
    have hsub : Icc v u ⊆ Ioi a := fun z hz => lt_of_lt_of_le hv hz.1
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hvu.le (hc.mono hsub) ⟨hvy.le, hyu.le⟩
    exact ⟨t, hsub ht, hty⟩

private lemma image_Ioi_eq_Ioi {a : ℝ} {h : ℝ → ℝ}
    (hc : ContinuousOn h (Ioi a)) (ha : StrictAntiOn h (Ioi a))
    (hna : ¬ BddAbove (h '' Ioi a)) (hbb : BddBelow (h '' Ioi a)) :
    h '' Ioi a = Ioi (sInf (h '' Ioi a)) := by
  set d := sInf (h '' Ioi a)
  have hne : (h '' Ioi a).Nonempty := ⟨h (a + 1), a + 1, mem_Ioi.mpr (by linarith), rfl⟩
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hgt : h (t + 1) < h t := ha ht (by change a < t + 1; linarith [mem_Ioi.mp ht]) (by linarith)
    exact lt_of_le_of_lt (csInf_le hbb ⟨t + 1, by change a < t + 1; linarith [mem_Ioi.mp ht], rfl⟩) hgt
  · intro hy
    obtain ⟨_, ⟨u, hu, rfl⟩, huy⟩ := exists_lt_of_csInf_lt hne hy
    have hnot : ¬ ∀ z ∈ h '' Ioi a, z ≤ y := fun hle => hna ⟨y, hle⟩
    push Not at hnot
    obtain ⟨_, ⟨v, hv, rfl⟩, hyv⟩ := hnot
    have hvu : v < u := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · linarith
      · have := ha hu hv hlt; linarith
    have hsub : Icc v u ⊆ Ioi a := fun z hz => lt_of_lt_of_le hv hz.1
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc' hvu.le (hc.mono hsub) ⟨huy.le, hyv.le⟩
    exact ⟨t, hsub ht, hty⟩

private lemma image_univ_of_unbounded {I : Set ℝ} (hI : I.OrdConnected) {h : ℝ → ℝ}
    (hc : ContinuousOn h I) (hnb : ¬ BddBelow (h '' I)) (hna : ¬ BddAbove (h '' I)) :
    h '' I = Set.univ := by
  ext y
  simp only [mem_univ, iff_true]
  have h1 : ¬ ∀ z ∈ h '' I, y ≤ z := fun hle => hnb ⟨y, hle⟩
  have h2 : ¬ ∀ z ∈ h '' I, z ≤ y := fun hle => hna ⟨y, hle⟩
  push Not at h1 h2
  obtain ⟨_, ⟨u, hu, rfl⟩, huy⟩ := h1
  obtain ⟨_, ⟨v, hv, rfl⟩, hyv⟩ := h2
  rcases le_total u v with huv | hvu
  · have hsub : Icc u v ⊆ I := hI.out hu hv
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc huv (hc.mono hsub) ⟨huy.le, hyv.le⟩
    exact ⟨t, hsub ht, hty⟩
  · have hsub : Icc v u ⊆ I := hI.out hv hu
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc' hvu (hc.mono hsub) ⟨huy.le, hyv.le⟩
    exact ⟨t, hsub ht, hty⟩

/-! ### Part 3: Overlap structure and Gale gluing lemma -/

private lemma overlap_no_bounded {M : Type*} [TopologicalSpace M] [T2Space M]
    (A B : Arc M) (hBA : ¬ Set.range B.f ⊆ Set.range A.f)
    {h : ℝ → ℝ} (hh_eq : ∀ t ∈ A.f ⁻¹' Set.range B.f, B.f (h t) = A.f t)
    (hh_cont : ContinuousOn h (A.f ⁻¹' Set.range B.f))
    (hh_inj : Set.InjOn h (A.f ⁻¹' Set.range B.f))
    {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ A.f ⁻¹' Set.range B.f)
    (ha : a ∉ A.f ⁻¹' Set.range B.f) (hb : b ∉ A.f ⁻¹' Set.range B.f) : False := by
  have hcont_ab : ContinuousOn h (Ioo a b) := hh_cont.mono hsub
  have hinj_ab : Set.InjOn h (Ioo a b) := hh_inj.mono hsub
  have hcontra (h_eff : ℝ → ℝ) (B' : Arc M)
      (hBA' : ¬ Set.range B'.f ⊆ Set.range A.f)
      (heq' : ∀ t ∈ Ioo a b, B'.f (h_eff t) = A.f t)
      (hcont' : ContinuousOn h_eff (Ioo a b))
      (hmono' : StrictMonoOn h_eff (Ioo a b))
      (ha' : a ∉ A.f ⁻¹' Set.range B'.f)
      (hb' : b ∉ A.f ⁻¹' Set.range B'.f) : False := by
    have hnb : ¬ BddBelow (h_eff '' Ioo a b) := by
      intro hbdd
      have htend := tendsto_sInf_of_strictMonoOn_right hab hmono' hbdd
      have h1 : Tendsto (fun t => B'.f (h_eff t)) (𝓝[>] a) (𝓝 (B'.f (sInf (h_eff '' Ioo a b)))) :=
        (B'.openEmb.continuous.tendsto _).comp htend
      have h2 : Tendsto A.f (𝓝[>] a) (𝓝 (A.f a)) :=
        (A.openEmb.continuous.tendsto a).mono_left nhdsWithin_le_nhds
      have hEq : (fun t => B'.f (h_eff t)) =ᶠ[𝓝[>] a] A.f := by
        filter_upwards [Ioo_mem_nhdsGT hab] with t ht
        exact heq' t ht
      have hsame : A.f a = B'.f (sInf (h_eff '' Ioo a b)) :=
        tendsto_nhds_unique h2 (h1.congr' hEq)
      exact ha' ⟨sInf (h_eff '' Ioo a b), hsame.symm⟩
    have hna : ¬ BddAbove (h_eff '' Ioo a b) := by
      intro hbdd
      have htend := tendsto_sSup_of_strictMonoOn_left hab hmono' hbdd
      have h1 : Tendsto (fun t => B'.f (h_eff t)) (𝓝[<] b) (𝓝 (B'.f (sSup (h_eff '' Ioo a b)))) :=
        (B'.openEmb.continuous.tendsto _).comp htend
      have h2 : Tendsto A.f (𝓝[<] b) (𝓝 (A.f b)) :=
        (A.openEmb.continuous.tendsto b).mono_left nhdsWithin_le_nhds
      have hEq : (fun t => B'.f (h_eff t)) =ᶠ[𝓝[<] b] A.f := by
        filter_upwards [Ioo_mem_nhdsLT hab] with t ht
        exact heq' t ht
      have hsame : A.f b = B'.f (sSup (h_eff '' Ioo a b)) :=
        tendsto_nhds_unique h2 (h1.congr' hEq)
      exact hb' ⟨sSup (h_eff '' Ioo a b), hsame.symm⟩
    have huniv := image_univ_of_unbounded ordConnected_Ioo hcont' hnb hna
    apply hBA'
    rintro _ ⟨s, rfl⟩
    have hs : s ∈ h_eff '' Ioo a b := by rw [huniv]; trivial
    obtain ⟨t, ht, rfl⟩ := hs
    exact ⟨t, (heq' t ht).symm⟩
  rcases strictMono_or_strictAnti_on_ordConnected ordConnected_Ioo hcont_ab hinj_ab with hm | hant
  · exact hcontra h B hBA (fun t ht => hh_eq t (hsub ht)) hcont_ab hm ha hb
  · refine hcontra (fun t => -h t) B.flip (by rwa [B.range_flip]) ?_ hcont_ab.neg ?_ ?_ ?_
    · intro t ht; simp [Arc.flip, hh_eq t (hsub ht)]
    · intro x hx y hy hxy; exact neg_lt_neg (hant hx hy hxy)
    · simpa [B.range_flip] using ha
    · simpa [B.range_flip] using hb

private lemma overlap_shape {M : Type*} [TopologicalSpace M] [T2Space M]
    (A B : Arc M) (hne : (Set.range A.f ∩ Set.range B.f).Nonempty)
    (hAB : ¬ Set.range A.f ⊆ Set.range B.f) (hBA : ¬ Set.range B.f ⊆ Set.range A.f)
    {h : ℝ → ℝ} (hh_eq : ∀ t ∈ A.f ⁻¹' Set.range B.f, B.f (h t) = A.f t)
    (hh_cont : ContinuousOn h (A.f ⁻¹' Set.range B.f))
    (hh_inj : Set.InjOn h (A.f ⁻¹' Set.range B.f)) :
    (∃ a : ℝ, A.f ⁻¹' Set.range B.f = Ioi a) ∨
    (∃ b : ℝ, A.f ⁻¹' Set.range B.f = Iio b) ∨
    (∃ b a : ℝ, b ≤ a ∧ A.f ⁻¹' Set.range B.f = Iio b ∪ Ioi a) := by
  set W := A.f ⁻¹' Set.range B.f
  have hW_open : IsOpen W := B.openEmb.isOpen_range.preimage A.openEmb.continuous
  have hW_ne : W.Nonempty := by
    obtain ⟨_, ⟨t, rfl⟩, hB⟩ := hne
    exact ⟨t, hB⟩
  have hW_not_univ : ∃ c : ℝ, c ∉ W := by
    by_contra h
    push Not at h
    apply hAB
    rintro _ ⟨t, rfl⟩
    exact h t
  obtain ⟨c, hc⟩ := hW_not_univ
  have hdown : ∀ x ∈ W, x < c → Iio x ⊆ W := by
    intro x hx hxc
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨z₀, hz₀_lt, hz₀_out⟩ := hnot
    set S_L := {z : ℝ | z < x ∧ z ∉ W}
    set S_R := {w : ℝ | x < w ∧ w ∉ W}
    have hSL_ne : S_L.Nonempty := ⟨z₀, hz₀_lt, hz₀_out⟩
    have hSL_ba : BddAbove S_L := ⟨x, fun z hz => hz.1.le⟩
    have hSR_ne : S_R.Nonempty := ⟨c, hxc, hc⟩
    have hSR_bb : BddBelow S_R := ⟨x, fun w hw => hw.1.le⟩
    set a := sSup S_L
    set b := sInf S_R
    have ha_le : a ≤ x := csSup_le hSL_ne fun z hz => hz.1.le
    have hx_le : x ≤ b := le_csInf hSR_ne fun w hw => hw.1.le
    have ha_out : a ∉ W := by
      intro haW
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open a haW
      obtain ⟨z, hz, hza⟩ := exists_lt_of_lt_csSup hSL_ne (by linarith : a - ε < a)
      have hz_le : z ≤ a := le_csSup hSL_ba hz
      have hzW : z ∈ W := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
      exact hz.2 hzW
    have hb_out : b ∉ W := by
      intro hbW
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open b hbW
      obtain ⟨w, hw, hwb⟩ := exists_lt_of_csInf_lt hSR_ne (by linarith : b < b + ε)
      have hb_le : b ≤ w := csInf_le hSR_bb hw
      have hwW : w ∈ W := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
      exact hw.2 hwW
    have ha_lt : a < x := lt_of_le_of_ne ha_le fun he => ha_out (he ▸ hx)
    have hx_lt : x < b := lt_of_le_of_ne hx_le fun he => hb_out (he ▸ hx)
    have hIoo : Ioo a b ⊆ W := by
      intro t ⟨hat, htb⟩
      rcases lt_trichotomy t x with htx | rfl | hxt
      · by_contra ht_out
        have : t ≤ a := le_csSup hSL_ba ⟨htx, ht_out⟩
        linarith
      · exact hx
      · by_contra ht_out
        have : b ≤ t := csInf_le hSR_bb ⟨hxt, ht_out⟩
        linarith
    exact overlap_no_bounded A B hBA hh_eq hh_cont hh_inj (ha_lt.trans hx_lt) hIoo ha_out hb_out
  have hup : ∀ x ∈ W, c < x → Ioi x ⊆ W := by
    intro x hx hcx
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨w₀, hw₀_gt, hw₀_out⟩ := hnot
    set S_L := {z : ℝ | z < x ∧ z ∉ W}
    set S_R := {w : ℝ | x < w ∧ w ∉ W}
    have hSL_ne : S_L.Nonempty := ⟨c, hcx, hc⟩
    have hSL_ba : BddAbove S_L := ⟨x, fun z hz => hz.1.le⟩
    have hSR_ne : S_R.Nonempty := ⟨w₀, hw₀_gt, hw₀_out⟩
    have hSR_bb : BddBelow S_R := ⟨x, fun w hw => hw.1.le⟩
    set a := sSup S_L
    set b := sInf S_R
    have ha_le : a ≤ x := csSup_le hSL_ne fun z hz => hz.1.le
    have hx_le : x ≤ b := le_csInf hSR_ne fun w hw => hw.1.le
    have ha_out : a ∉ W := by
      intro haW
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open a haW
      obtain ⟨z, hz, hza⟩ := exists_lt_of_lt_csSup hSL_ne (by linarith : a - ε < a)
      have hz_le : z ≤ a := le_csSup hSL_ba hz
      have hzW : z ∈ W := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
      exact hz.2 hzW
    have hb_out : b ∉ W := by
      intro hbW
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open b hbW
      obtain ⟨w, hw, hwb⟩ := exists_lt_of_csInf_lt hSR_ne (by linarith : b < b + ε)
      have hb_le : b ≤ w := csInf_le hSR_bb hw
      have hwW : w ∈ W := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
      exact hw.2 hwW
    have ha_lt : a < x := lt_of_le_of_ne ha_le fun he => ha_out (he ▸ hx)
    have hx_lt : x < b := lt_of_le_of_ne hx_le fun he => hb_out (he ▸ hx)
    have hIoo : Ioo a b ⊆ W := by
      intro t ⟨hat, htb⟩
      rcases lt_trichotomy t x with htx | rfl | hxt
      · by_contra ht_out
        have : t ≤ a := le_csSup hSL_ba ⟨htx, ht_out⟩
        linarith
      · exact hx
      · by_contra ht_out
        have : b ≤ t := csInf_le hSR_bb ⟨hxt, ht_out⟩
        linarith
    exact overlap_no_bounded A B hBA hh_eq hh_cont hh_inj (ha_lt.trans hx_lt) hIoo ha_out hb_out
  set WL := W ∩ Iio c
  set WR := W ∩ Ioi c
  have hW_union : W = WL ∪ WR := by
    ext t
    simp only [WL, WR, mem_union, mem_inter_iff, mem_Iio, mem_Ioi]
    constructor
    · intro ht
      rcases lt_trichotomy t c with hlt | rfl | hgt
      · exact Or.inl ⟨ht, hlt⟩
      · exact absurd ht hc
      · exact Or.inr ⟨ht, hgt⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hWL_eq (hL : WL.Nonempty) : WL = Iio (sSup WL) ∧ sSup WL ≤ c := by
    have hba : BddAbove WL := ⟨c, fun t ht => ht.2.le⟩
    set b := sSup WL
    have hbc : b ≤ c := csSup_le hL fun t ht => ht.2.le
    refine ⟨?_, hbc⟩
    ext t
    constructor
    · intro ht
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open t ht.1
      set t' := min (t + ε / 2) ((t + c) / 2)
      have htt' : t < t' := lt_min (by linarith) (by linarith [mem_Iio.mp ht.2])
      have ht'c : t' < c := lt_of_le_of_lt (min_le_right _ _) (by linarith [mem_Iio.mp ht.2])
      have ht'W : t' ∈ W := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : t' ≤ t + ε / 2 := min_le_left _ _
        exact ⟨by linarith, by linarith⟩)
      exact lt_of_lt_of_le htt' (le_csSup hba ⟨ht'W, ht'c⟩)
    · intro ht
      obtain ⟨x, hx, htx⟩ := exists_lt_of_lt_csSup hL ht
      exact ⟨hdown x hx.1 hx.2 htx, htx.trans hx.2⟩
  have hWR_eq (hR : WR.Nonempty) : WR = Ioi (sInf WR) ∧ c ≤ sInf WR := by
    have hbb : BddBelow WR := ⟨c, fun t ht => ht.2.le⟩
    set a := sInf WR
    have hca : c ≤ a := le_csInf hR fun t ht => ht.2.le
    refine ⟨?_, hca⟩
    ext t
    constructor
    · intro ht
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open t ht.1
      set t' := max (t - ε / 2) ((c + t) / 2)
      have ht't : t' < t := max_lt (by linarith) (by linarith [mem_Ioi.mp ht.2])
      have hct' : c < t' := lt_of_lt_of_le (by linarith [mem_Ioi.mp ht.2]) (le_max_right _ _)
      have ht'W : t' ∈ W := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : t - ε / 2 ≤ t' := le_max_left _ _
        exact ⟨by linarith, by linarith⟩)
      exact lt_of_le_of_lt (csInf_le hbb ⟨ht'W, hct'⟩) ht't
    · intro ht
      obtain ⟨x, hx, hxt⟩ := exists_lt_of_csInf_lt hR ht
      exact ⟨hup x hx.1 hx.2 hxt, hx.2.trans hxt⟩
  by_cases hL : WL.Nonempty <;> by_cases hR : WR.Nonempty
  · obtain ⟨eL, hbc⟩ := hWL_eq hL
    obtain ⟨eR, hca⟩ := hWR_eq hR
    exact Or.inr (Or.inr ⟨sSup WL, sInf WR, hbc.trans hca, by
      conv_lhs => rw [hW_union, eL, eR]⟩)
  · obtain ⟨eL, _⟩ := hWL_eq hL
    have hR0 : WR = ∅ := Set.not_nonempty_iff_eq_empty.mp hR
    exact Or.inr (Or.inl ⟨sSup WL, by
      conv_lhs => rw [hW_union, eL, hR0, union_empty]⟩)
  · obtain ⟨eR, _⟩ := hWR_eq hR
    have hL0 : WL = ∅ := Set.not_nonempty_iff_eq_empty.mp hL
    exact Or.inl ⟨sInf WR, by
      conv_lhs => rw [hW_union, hL0, empty_union, eR]⟩
  · exfalso
    obtain ⟨t, ht⟩ := hW_ne
    rw [hW_union] at ht
    rcases ht with htL | htR
    · exact hL ⟨t, htL⟩
    · exact hR ⟨t, htR⟩

private lemma ray_image_upper {M : Type*} [TopologicalSpace M] [T2Space M]
    (A B : Arc M) (hBA : ¬ Set.range B.f ⊆ Set.range A.f)
    {h : ℝ → ℝ} (hh_eq : ∀ t ∈ A.f ⁻¹' Set.range B.f, B.f (h t) = A.f t)
    (hh_cont : ContinuousOn h (A.f ⁻¹' Set.range B.f))
    (hh_inj : Set.InjOn h (A.f ⁻¹' Set.range B.f))
    {a : ℝ} (hsub : Ioi a ⊆ A.f ⁻¹' Set.range B.f) (ha : a ∉ A.f ⁻¹' Set.range B.f) :
    (StrictMonoOn h (Ioi a) ∧ ∃ d : ℝ, h '' Ioi a = Iio d) ∨
    (StrictAntiOn h (Ioi a) ∧ ∃ d : ℝ, h '' Ioi a = Ioi d) := by
  have hc := hh_cont.mono hsub
  have hi := hh_inj.mono hsub
  rcases strictMono_or_strictAnti_on_ordConnected ordConnected_Ioi hc hi with hm | hant
  · left
    have hnb : ¬ BddBelow (h '' Ioi a) := by
      intro hbdd
      have htend := tendsto_sInf_of_strictMonoOn_Ioi hm hbdd
      have h1 : Tendsto (fun t => B.f (h t)) (𝓝[>] a) (𝓝 (B.f (sInf (h '' Ioi a)))) :=
        (B.openEmb.continuous.tendsto _).comp htend
      have h2 : Tendsto A.f (𝓝[>] a) (𝓝 (A.f a)) :=
        (A.openEmb.continuous.tendsto a).mono_left nhdsWithin_le_nhds
      have hEq : (fun t => B.f (h t)) =ᶠ[𝓝[>] a] A.f := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hh_eq t (hsub ht)
      exact ha ⟨sInf (h '' Ioi a), (tendsto_nhds_unique h2 (h1.congr' hEq)).symm⟩
    have hba : BddAbove (h '' Ioi a) := by
      by_contra hna
      have huniv := image_univ_of_unbounded ordConnected_Ioi hc hnb hna
      apply hBA
      rintro _ ⟨s, rfl⟩
      have hs : s ∈ h '' Ioi a := by rw [huniv]; trivial
      obtain ⟨t, ht, rfl⟩ := hs
      exact ⟨t, (hh_eq t (hsub ht)).symm⟩
    exact ⟨hm, sSup (h '' Ioi a), image_Ioi_eq_Iio hc hm hnb hba⟩
  · right
    have hna : ¬ BddAbove (h '' Ioi a) := by
      intro hbdd
      have htend := tendsto_sSup_of_strictAntiOn_Ioi hant hbdd
      have h1 : Tendsto (fun t => B.f (h t)) (𝓝[>] a) (𝓝 (B.f (sSup (h '' Ioi a)))) :=
        (B.openEmb.continuous.tendsto _).comp htend
      have h2 : Tendsto A.f (𝓝[>] a) (𝓝 (A.f a)) :=
        (A.openEmb.continuous.tendsto a).mono_left nhdsWithin_le_nhds
      have hEq : (fun t => B.f (h t)) =ᶠ[𝓝[>] a] A.f := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hh_eq t (hsub ht)
      exact ha ⟨sSup (h '' Ioi a), (tendsto_nhds_unique h2 (h1.congr' hEq)).symm⟩
    have hbb : BddBelow (h '' Ioi a) := by
      by_contra hnb
      have huniv := image_univ_of_unbounded ordConnected_Ioi hc hnb hna
      apply hBA
      rintro _ ⟨s, rfl⟩
      have hs : s ∈ h '' Ioi a := by rw [huniv]; trivial
      obtain ⟨t, ht, rfl⟩ := hs
      exact ⟨t, (hh_eq t (hsub ht)).symm⟩
    exact ⟨hant, sInf (h '' Ioi a), image_Ioi_eq_Ioi hc hant hna hbb⟩

private lemma glue_one_ray {M : Type*} [TopologicalSpace M]
    (A B : Arc M) {a d : ℝ}
    (hW : A.f ⁻¹' Set.range B.f = Ioi a)
    {h : ℝ → ℝ} (hh_eq : ∀ t ∈ Ioi a, B.f (h t) = A.f t)
    (hh_cont : ContinuousOn h (Ioi a))
    (hh_mono : StrictMonoOn h (Ioi a))
    (hh_img : h '' Ioi a = Iio d) :
    ∃ C : Arc M, Set.range C.f = Set.range A.f ∪ Set.range B.f := by
  let t₁ : ℝ := a + 1
  have ht₁ : t₁ ∈ Ioi a := by change a < a + 1; linarith
  let s₁ : ℝ := h t₁
  have hs₁_lt : s₁ < d := by
    have : s₁ ∈ h '' Ioi a := ⟨t₁, ht₁, rfl⟩
    rwa [hh_img] at this
  have hAt1 : A.f t₁ = B.f s₁ := (hh_eq t₁ ht₁).symm
  let g : ℝ → M := fun u => if u ≤ 0 then A.f (t₁ + u) else B.f (s₁ + u)
  have hg_cont : Continuous g := by
    refine Continuous.if_le (A.openEmb.continuous.comp (continuous_const.add continuous_id))
      (B.openEmb.continuous.comp (continuous_const.add continuous_id))
      continuous_id continuous_const ?_
    intro u hu
    subst hu
    simp [hAt1]
  have hg_inj : Function.Injective g := by
    intro u₁ u₂ heq
    by_cases h1 : u₁ ≤ 0 <;> by_cases h2 : u₂ ≤ 0
    · simp only [g, h1, h2, if_true] at heq
      have := A.openEmb.injective heq
      linarith
    · simp only [g, h1, h2, if_true, if_false] at heq
      have hmem : t₁ + u₁ ∈ Ioi a := by
        rw [← hW]
        exact ⟨s₁ + u₂, heq.symm⟩
      have hheq : h (t₁ + u₁) = s₁ + u₂ := B.openEmb.injective ((hh_eq _ hmem).trans heq)
      have hle : h (t₁ + u₁) ≤ s₁ := by
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · simp [s₁]
        · exact (hh_mono hmem ht₁ (by linarith)).le
      linarith
    · simp only [g, h1, h2, if_true, if_false] at heq
      have hmem : t₁ + u₂ ∈ Ioi a := by
        rw [← hW]
        exact ⟨s₁ + u₁, heq⟩
      have hheq : h (t₁ + u₂) = s₁ + u₁ := B.openEmb.injective ((hh_eq _ hmem).trans heq.symm)
      have hle : h (t₁ + u₂) ≤ s₁ := by
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · simp [s₁]
        · exact (hh_mono hmem ht₁ (by linarith)).le
      linarith
    · simp only [g, h1, h2, if_false] at heq
      have := B.openEmb.injective heq
      linarith
  have hg_range : Set.range g = Set.range A.f ∪ Set.range B.f := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      dsimp only [g]
      split_ifs
      · exact Or.inl ⟨t₁ + u, rfl⟩
      · exact Or.inr ⟨s₁ + u, rfl⟩
    · rintro (⟨t, rfl⟩ | ⟨s, rfl⟩)
      · by_cases ht : t ≤ t₁
        · refine ⟨t - t₁, ?_⟩
          simp [g, show t - t₁ ≤ 0 by linarith]
        · push Not at ht
          have hta : t ∈ Ioi a := by change a < t; linarith [mem_Ioi.mp ht₁]
          have hgt : s₁ < h t := hh_mono ht₁ hta ht
          refine ⟨h t - s₁, ?_⟩
          simp [g, show ¬ h t - s₁ ≤ 0 by linarith, hh_eq t hta]
      · by_cases hs : s₁ ≤ s
        · refine ⟨s - s₁, ?_⟩
          rcases eq_or_lt_of_le hs with rfl | hlt
          · simp [g, hAt1]
          · simp [g, show ¬ s - s₁ ≤ 0 by linarith]
        · push Not at hs
          have hsd : s ∈ Iio d := lt_trans hs hs₁_lt
          rw [← hh_img] at hsd
          obtain ⟨t, ht, rfl⟩ := hsd
          have htt₁ : t < t₁ := by
            by_contra hge
            push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hlt
            · exact lt_irrefl _ hs
            · exact absurd (hh_mono ht₁ ht hlt) (not_lt.mpr hs.le)
          refine ⟨t - t₁, ?_⟩
          simp [g, show t - t₁ ≤ 0 by linarith, hh_eq t ht]
  have hg_open_map : IsOpenMap g := by
    intro U hU
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨u, hu, rfl⟩
    by_cases hneg : u < 0
    · set U₁ := U ∩ Iio 0
      have hU₁ : IsOpen U₁ := hU.inter isOpen_Iio
      have hU₁_img : g '' U₁ = A.f '' ((fun v => t₁ + v) '' U₁) := by
        ext y; simp only [mem_image, U₁, mem_inter_iff, mem_Iio]
        constructor
        · rintro ⟨v, ⟨hv, hv0⟩, rfl⟩
          exact ⟨t₁ + v, ⟨v, ⟨hv, hv0⟩, rfl⟩, by simp [g, hv0.le]⟩
        · rintro ⟨_, ⟨v, ⟨hv, hv0⟩, rfl⟩, rfl⟩
          exact ⟨v, ⟨hv, hv0⟩, by simp [g, hv0.le]⟩
      refine ⟨g '' U₁, image_mono inter_subset_left, ?_, ⟨u, ⟨hu, hneg⟩, rfl⟩⟩
      rw [hU₁_img]
      exact A.openEmb.isOpenMap _ ((Homeomorph.addLeft t₁).isOpenMap _ hU₁)
    · by_cases hpos : 0 < u
      · set U₂ := U ∩ Ioi 0
        have hU₂ : IsOpen U₂ := hU.inter isOpen_Ioi
        have hU₂_img : g '' U₂ = B.f '' ((fun v => s₁ + v) '' U₂) := by
          ext y; simp only [mem_image, U₂, mem_inter_iff, mem_Ioi]
          constructor
          · rintro ⟨v, ⟨hv, hv0⟩, rfl⟩
            exact ⟨s₁ + v, ⟨v, ⟨hv, hv0⟩, rfl⟩, by simp [g, not_le.mpr hv0]⟩
          · rintro ⟨_, ⟨v, ⟨hv, hv0⟩, rfl⟩, rfl⟩
            exact ⟨v, ⟨hv, hv0⟩, by simp [g, not_le.mpr hv0]⟩
        refine ⟨g '' U₂, image_mono inter_subset_left, ?_, ⟨u, ⟨hu, hpos⟩, rfl⟩⟩
        rw [hU₂_img]
        exact B.openEmb.isOpenMap _ ((Homeomorph.addLeft s₁).isOpenMap _ hU₂)
      · have hu0 : u = 0 := by linarith
        subst hu0
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 hu
        have hIoo_U : Ioo (-ε) ε ⊆ U := by
          intro v hv
          apply hball
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
          exact hv
        set δ₁ := min (ε / 2) (1 / 2 : ℝ)
        have hδ₁ : 0 < δ₁ := lt_min (by linarith) (by norm_num)
        have hopen_pre : IsOpen ((Ioi a) ∩ h ⁻¹' Iio (s₁ + ε / 2)) :=
          hh_cont.isOpen_inter_preimage isOpen_Ioi isOpen_Iio
        have ht₁_in : t₁ ∈ (Ioi a) ∩ h ⁻¹' Iio (s₁ + ε / 2) :=
          ⟨ht₁, by show s₁ < s₁ + ε / 2; linarith⟩
        obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hopen_pre t₁ ht₁_in
        set δ := min δ₁ δ₂
        have hδ : 0 < δ := lt_min hδ₁ hδ₂
        have hV_sub : A.f '' Ioo (t₁ - δ) (t₁ + δ) ⊆ g '' U := by
          rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
          by_cases hle : t ≤ t₁
          · refine ⟨t - t₁, hIoo_U ⟨by linarith [min_le_left δ₁ δ₂, min_le_left (ε / 2) (1 / 2 : ℝ)], by linarith⟩, ?_⟩
            simp [g, show t - t₁ ≤ 0 by linarith]
          · push Not at hle
            have ht_in : t ∈ (Ioi a) ∩ h ⁻¹' Iio (s₁ + ε / 2) := hball₂ (by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have : δ ≤ δ₂ := min_le_right _ _
              exact ⟨by linarith, by linarith⟩)
            have hs_gt : s₁ < h t := hh_mono ht₁ ht_in.1 hle
            have hs_lt : h t < s₁ + ε / 2 := ht_in.2
            refine ⟨h t - s₁, hIoo_U ⟨by linarith, by linarith⟩, ?_⟩
            simp [g, show ¬ h t - s₁ ≤ 0 by linarith, hh_eq t ht_in.1]
        refine ⟨A.f '' Ioo (t₁ - δ) (t₁ + δ), hV_sub, A.openEmb.isOpenMap _ isOpen_Ioo,
          ⟨t₁, ⟨by linarith, by linarith⟩, by simp [g]⟩⟩
  exact ⟨⟨g, IsOpenEmbedding.of_continuous_injective_isOpenMap hg_cont hg_inj hg_open_map⟩, hg_range⟩

private lemma glue_two_rays_circle {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (A B : Arc M) {b a d₁ d₂ : ℝ} (hba : b ≤ a) (hd : d₁ ≤ d₂)
    (hW : A.f ⁻¹' Set.range B.f = Iio b ∪ Ioi a)
    {h : ℝ → ℝ} (hh_eq : ∀ t ∈ Iio b ∪ Ioi a, B.f (h t) = A.f t)
    (hh_monoR : StrictMonoOn h (Ioi a)) (hh_imgR : h '' Ioi a = Iio d₁)
    (hh_monoL : StrictMonoOn h (Iio b)) (hh_imgL : h '' Iio b = Ioi d₂) :
    Nonempty (M ≃ₜ Circle) := by
  let t₁ : ℝ := a + 1
  let t₂ : ℝ := b - 1
  have ht₁ : t₁ ∈ Ioi a := by change a < a + 1; linarith
  have ht₂ : t₂ ∈ Iio b := by change b - 1 < b; linarith
  let s₁ : ℝ := h t₁
  let s₂ : ℝ := h t₂
  have hs₁_lt : s₁ < d₁ := by
    have : s₁ ∈ h '' Ioi a := ⟨t₁, ht₁, rfl⟩
    rwa [hh_imgR] at this
  have hs₂_gt : d₂ < s₂ := by
    have : s₂ ∈ h '' Iio b := ⟨t₂, ht₂, rfl⟩
    rwa [hh_imgL] at this
  have ht_lt : t₂ < t₁ := by dsimp [t₁, t₂]; linarith
  have hs_lt : s₁ < s₂ := by linarith
  have hAt1 : A.f t₁ = B.f s₁ := (hh_eq t₁ (Or.inr ht₁)).symm
  have hAt2 : A.f t₂ = B.f s₂ := (hh_eq t₂ (Or.inl ht₂)).symm
  let ψ : Circle → M := fun z =>
    if 0 ≤ (z : ℂ).im then
      A.f (t₂ + (t₁ - t₂) * (1 - (z : ℂ).re) / 2)
    else
      B.f (s₁ + (s₂ - s₁) * (1 + (z : ℂ).re) / 2)
  have hnorm_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have hn : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hsq := Complex.sq_norm (z : ℂ)
    rw [hn, one_pow, Complex.normSq_apply] at hsq
    nlinarith
  have hre_bounds (z : Circle) : -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := by
    have hsq := hnorm_sq z
    constructor <;> nlinarith [sq_nonneg (z : ℂ).im]
  have hψ_cont : Continuous ψ := by
    refine Continuous.if_le ?_ ?_ continuous_const (Complex.continuous_im.comp continuous_subtype_val) ?_
    · exact A.openEmb.continuous.comp (by fun_prop)
    · exact B.openEmb.continuous.comp (by fun_prop)
    · intro z hzim
      have hsq := hnorm_sq z
      rw [← hzim] at hsq
      have hre : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
        have : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h1 | h2 <;> [left; right] <;> linarith
      rcases hre with h1 | h2
      · rw [h1]; ring_nf; exact hAt2
      · rw [h2]; ring_nf; exact hAt1
  have hψ_inj : Function.Injective ψ := by
    intro z w heq
    have hsame (hre : (z : ℂ).re = (w : ℂ).re) (him : (z : ℂ).im = (w : ℂ).im) : z = w :=
      Subtype.ext (Complex.ext hre him)
    by_cases hz : 0 ≤ (z : ℂ).im <;> by_cases hw : 0 ≤ (w : ℂ).im
    · simp only [ψ, hz, hw, if_true] at heq
      have h1 := A.openEmb.injective heq
      have hre : (z : ℂ).re = (w : ℂ).re := by nlinarith
      have him_sq : (z : ℂ).im ^ 2 = (w : ℂ).im ^ 2 := by
        have hnz := hnorm_sq z; have hnw := hnorm_sq w; rw [hre] at hnz; linarith
      have him : (z : ℂ).im = (w : ℂ).im := by
        have hfac : ((z : ℂ).im - (w : ℂ).im) * ((z : ℂ).im + (w : ℂ).im) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h | h <;> linarith
      exact hsame hre him
    · simp only [ψ, hz, hw, if_true, if_false] at heq
      push Not at hw
      have hre_w : -1 < (w : ℂ).re ∧ (w : ℂ).re < 1 := by
        have := hnorm_sq w
        have : 0 < (w : ℂ).im ^ 2 := sq_pos_of_neg hw
        constructor <;> nlinarith
      set t := t₂ + (t₁ - t₂) * (1 - (z : ℂ).re) / 2
      set s := s₁ + (s₂ - s₁) * (1 + (w : ℂ).re) / 2
      have ht_mem : t₂ ≤ t ∧ t ≤ t₁ := by
        obtain ⟨h1, h2⟩ := hre_bounds z
        constructor <;> dsimp [t] <;> nlinarith
      have hs_mem : s₁ < s ∧ s < s₂ := by
        constructor <;> dsimp [s] <;> nlinarith
      have htW : t ∈ Iio b ∪ Ioi a := by
        rw [← hW]; exact ⟨s, heq.symm⟩
      have hht : h t = s := B.openEmb.injective ((hh_eq t htW).trans heq)
      rcases htW with htb | hta
      · rcases eq_or_lt_of_le ht_mem.1 with ht2 | ht2
        · have : s = s₂ := by rw [← hht, ← ht2]
          linarith
        · have := hh_monoL ht₂ htb ht2
          linarith
      · rcases eq_or_lt_of_le ht_mem.2 with ht1 | ht1
        · have : s = s₁ := by rw [← hht, ht1]
          linarith
        · have := hh_monoR hta ht₁ ht1
          linarith
    · simp only [ψ, hz, hw, if_true, if_false] at heq
      push Not at hz
      have hre_z : -1 < (z : ℂ).re ∧ (z : ℂ).re < 1 := by
        have := hnorm_sq z
        have : 0 < (z : ℂ).im ^ 2 := sq_pos_of_neg hz
        constructor <;> nlinarith
      set t := t₂ + (t₁ - t₂) * (1 - (w : ℂ).re) / 2
      set s := s₁ + (s₂ - s₁) * (1 + (z : ℂ).re) / 2
      have ht_mem : t₂ ≤ t ∧ t ≤ t₁ := by
        obtain ⟨h1, h2⟩ := hre_bounds w
        constructor <;> dsimp [t] <;> nlinarith
      have hs_mem : s₁ < s ∧ s < s₂ := by
        constructor <;> dsimp [s] <;> nlinarith
      have htW : t ∈ Iio b ∪ Ioi a := by
        rw [← hW]; exact ⟨s, heq⟩
      have hht : h t = s := B.openEmb.injective ((hh_eq t htW).trans heq.symm)
      rcases htW with htb | hta
      · rcases eq_or_lt_of_le ht_mem.1 with ht2 | ht2
        · have : s = s₂ := by rw [← hht, ← ht2]
          linarith
        · have := hh_monoL ht₂ htb ht2
          linarith
      · rcases eq_or_lt_of_le ht_mem.2 with ht1 | ht1
        · have : s = s₁ := by rw [← hht, ht1]
          linarith
        · have := hh_monoR hta ht₁ ht1
          linarith
    · simp only [ψ, hz, hw, if_false] at heq
      push Not at hz hw
      have h1 := B.openEmb.injective heq
      have hre : (z : ℂ).re = (w : ℂ).re := by nlinarith
      have him_sq : (z : ℂ).im ^ 2 = (w : ℂ).im ^ 2 := by
        have hnz := hnorm_sq z; have hnw := hnorm_sq w; rw [hre] at hnz; linarith
      have him : (z : ℂ).im = (w : ℂ).im := by
        have hfac : ((z : ℂ).im - (w : ℂ).im) * ((z : ℂ).im + (w : ℂ).im) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h | h <;> linarith
      exact hsame hre him
  have hmk_upper (x : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
      ∃ z : Circle, (z : ℂ).re = x ∧ 0 ≤ (z : ℂ).im := by
    have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith
    let c : ℂ := ⟨x, Real.sqrt (1 - x ^ 2)⟩
    have hc : ‖c‖ = 1 := by
      have hsq : ‖c‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp [c]
        have : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 1 - x ^ 2 := Real.mul_self_sqrt hnn
        linarith
      nlinarith [norm_nonneg c]
    exact ⟨⟨c, mem_sphere_zero_iff_norm.mpr hc⟩, rfl, Real.sqrt_nonneg _⟩
  have hmk_lower (x : ℝ) (hx1 : -1 < x) (hx2 : x < 1) :
      ∃ z : Circle, (z : ℂ).re = x ∧ (z : ℂ).im < 0 := by
    have hpos : 0 < 1 - x ^ 2 := by nlinarith
    let c : ℂ := ⟨x, -Real.sqrt (1 - x ^ 2)⟩
    have hc : ‖c‖ = 1 := by
      have hsq : ‖c‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp [c]
        have : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) = 1 - x ^ 2 := Real.mul_self_sqrt hpos.le
        linarith
      nlinarith [norm_nonneg c]
    exact ⟨⟨c, mem_sphere_zero_iff_norm.mpr hc⟩, rfl, neg_lt_zero.mpr (Real.sqrt_pos.mpr hpos)⟩
  have hA_in (t : ℝ) (ht1 : t₂ ≤ t) (ht2 : t ≤ t₁) : A.f t ∈ Set.range ψ := by
    let x := 1 - 2 * (t - t₂) / (t₁ - t₂)
    have hx1 : -1 ≤ x := by
      dsimp [x]
      have hdiv : 2 * (t - t₂) / (t₁ - t₂) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith
    have hx2 : x ≤ 1 := by dsimp [x]; rw [sub_le_self_iff]; exact div_nonneg (by linarith) (by linarith)
    obtain ⟨z, hzr, hzi⟩ := hmk_upper x hx1 hx2
    refine ⟨z, ?_⟩
    simp only [ψ, hzi, if_true, hzr]
    congr 1
    dsimp [x]
    field_simp [(sub_pos.mpr ht_lt).ne']
    ring
  have hB_in (s : ℝ) (hs1 : s₁ < s) (hs2 : s < s₂) : B.f s ∈ Set.range ψ := by
    let x := 2 * (s - s₁) / (s₂ - s₁) - 1
    have hx1 : -1 < x := by
      dsimp [x]
      have : 0 < 2 * (s - s₁) / (s₂ - s₁) := div_pos (by linarith) (by linarith)
      linarith
    have hx2 : x < 1 := by
      dsimp [x]
      have : 2 * (s - s₁) / (s₂ - s₁) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    obtain ⟨z, hzr, hzi⟩ := hmk_lower x hx1 hx2
    refine ⟨z, ?_⟩
    simp only [ψ, not_le.mpr hzi, if_false, hzr]
    congr 1
    dsimp [x]
    field_simp [(sub_pos.mpr hs_lt).ne']
    ring
  have hψ_range : Set.range ψ = Set.range A.f ∪ Set.range B.f := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      dsimp only [ψ]
      split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    · rintro (⟨t, rfl⟩ | ⟨s, rfl⟩)
      · by_cases h1 : t < t₂
        · have htb : t ∈ Iio b := lt_trans h1 ht₂
          have hs_gt : d₂ < h t := by
            have : h t ∈ h '' Iio b := ⟨t, htb, rfl⟩
            rwa [hh_imgL] at this
          have hs_lt2 : h t < s₂ := hh_monoL htb ht₂ h1
          rw [← hh_eq t (Or.inl htb)]
          exact hB_in (h t) (by linarith) hs_lt2
        · by_cases h2 : t₁ < t
          · have hta : t ∈ Ioi a := lt_trans ht₁ h2
            have hs_lt1 : h t < d₁ := by
              have : h t ∈ h '' Ioi a := ⟨t, hta, rfl⟩
              rwa [hh_imgR] at this
            have hs_gt1 : s₁ < h t := hh_monoR ht₁ hta h2
            rw [← hh_eq t (Or.inr hta)]
            exact hB_in (h t) hs_gt1 (by linarith)
          · exact hA_in t (not_lt.mp h1) (not_lt.mp h2)
      · by_cases h1 : s ≤ s₁
        · have hsd : s ∈ Iio d₁ := lt_of_le_of_lt h1 hs₁_lt
          rw [← hh_imgR] at hsd
          obtain ⟨t, hta, rfl⟩ := hsd
          have htt1 : t ≤ t₁ := by
            by_contra hgt
            push Not at hgt
            exact absurd (hh_monoR ht₁ hta hgt) (not_lt.mpr h1)
          rw [hh_eq t (Or.inr hta)]
          exact hA_in t (by linarith [mem_Ioi.mp hta]) htt1
        · by_cases h2 : s₂ ≤ s
          · have hsd : s ∈ Ioi d₂ := lt_of_lt_of_le hs₂_gt h2
            rw [← hh_imgL] at hsd
            obtain ⟨t, htb, rfl⟩ := hsd
            have ht2t : t₂ ≤ t := by
              by_contra hlt
              push Not at hlt
              exact absurd (hh_monoL htb ht₂ hlt) (not_lt.mpr h2)
            rw [hh_eq t (Or.inl htb)]
            exact hA_in t ht2t (by linarith [mem_Iio.mp htb])
          · exact hB_in s (not_le.mp h1) (not_le.mp h2)
  have hrange_open : IsOpen (Set.range ψ) := by
    rw [hψ_range]
    exact A.openEmb.isOpen_range.union B.openEmb.isOpen_range
  have hrange_closed : IsClosed (Set.range ψ) := (isCompact_range hψ_cont).isClosed
  have hrange_ne : (Set.range ψ).Nonempty := ⟨ψ 1, 1, rfl⟩
  have hrange_univ : Set.range ψ = Set.univ :=
    (isClopen_iff.mp ⟨hrange_closed, hrange_open⟩).resolve_left hrange_ne.ne_empty
  have hψ_surj : Function.Surjective ψ := Set.range_eq_univ.mp hrange_univ
  let e : Circle ≃ₜ M := hψ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩)
  exact ⟨e.symm⟩

private lemma gale_glue {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (A B : Arc M) (hne : (Set.range A.f ∩ Set.range B.f).Nonempty)
    (hAB : ¬ Set.range A.f ⊆ Set.range B.f) (hBA : ¬ Set.range B.f ⊆ Set.range A.f) :
    (∃ C : Arc M, Set.range C.f = Set.range A.f ∪ Set.range B.f) ∨ Nonempty (M ≃ₜ Circle) := by
  classical
  have mk_h (X Y : Arc M) :
      ∃ h : ℝ → ℝ,
        (∀ t ∈ X.f ⁻¹' Set.range Y.f, Y.f (h t) = X.f t) ∧
        ContinuousOn h (X.f ⁻¹' Set.range Y.f) ∧
        Set.InjOn h (X.f ⁻¹' Set.range Y.f) := by
    let h : ℝ → ℝ := fun t => if ht : t ∈ X.f ⁻¹' Set.range Y.f then Classical.choose ht else 0
    have heq : ∀ t ∈ X.f ⁻¹' Set.range Y.f, Y.f (h t) = X.f t := by
      intro t ht
      simp only [h, dif_pos ht]
      exact Classical.choose_spec ht
    have hcont : ContinuousOn h (X.f ⁻¹' Set.range Y.f) := by
      rw [Y.openEmb.isInducing.continuousOn_iff]
      exact X.openEmb.continuous.continuousOn.congr fun t ht => (heq t ht)
    have hinj : Set.InjOn h (X.f ⁻¹' Set.range Y.f) := by
      intro t₁ ht₁ t₂ ht₂ h12
      apply X.openEmb.injective
      rw [← heq t₁ ht₁, ← heq t₂ ht₂, h12]
    exact ⟨h, heq, hcont, hinj⟩
  obtain ⟨h, hh_eq, hh_cont, hh_inj⟩ := mk_h A B
  rcases overlap_shape A B hne hAB hBA hh_eq hh_cont hh_inj with
    ⟨a, hW⟩ | ⟨b, hW⟩ | ⟨b, a, hba, hW⟩
  · -- Single upper ray W = Ioi a
    left
    have ha : a ∉ A.f ⁻¹' Set.range B.f := by rw [hW]; simp
    rcases ray_image_upper A B hBA hh_eq hh_cont hh_inj (by rw [hW]) ha with
      ⟨hm, d, himg⟩ | ⟨hant, d, himg⟩
    · exact glue_one_ray A B hW (fun t ht => hh_eq t (by rwa [hW])) (by rwa [hW] at hh_cont) hm himg
    · have hW' : A.f ⁻¹' Set.range B.flip.f = Ioi a := by rw [B.range_flip, hW]
      have h1 := glue_one_ray A B.flip hW'
        (h := fun t => -h t)
        (fun t ht => by simp [Arc.flip, hh_eq t (by rwa [hW])])
        (by rw [hW] at hh_cont; exact hh_cont.neg)
        (fun x hx y hy hxy => neg_lt_neg (hant hx hy hxy))
        (by
          ext y
          constructor
          · rintro ⟨t, ht, rfl⟩
            have : h t ∈ h '' Ioi a := ⟨t, ht, rfl⟩
            rw [himg] at this
            change -h t < -d
            linarith [mem_Ioi.mp this]
          · intro hy
            have : -y ∈ Ioi d := by change d < -y; linarith [mem_Iio.mp hy]
            rw [← himg] at this
            obtain ⟨t, ht, hty⟩ := this
            exact ⟨t, ht, by linarith⟩)
      simpa [B.range_flip] using h1
  · -- Single lower ray W = Iio b: flip A to reduce to upper ray!
    left
    have hW' : A.flip.f ⁻¹' Set.range B.f = Ioi (-b) := by
      ext t
      change A.f (-t) ∈ Set.range B.f ↔ -b < t
      change -t ∈ A.f ⁻¹' Set.range B.f ↔ -b < t
      rw [hW]
      change -t < b ↔ -b < t
      constructor <;> intro h <;> linarith
    obtain ⟨h', hh'_eq, hh'_cont, hh'_inj⟩ := mk_h A.flip B
    have ha : -b ∉ A.flip.f ⁻¹' Set.range B.f := by rw [hW']; simp
    have hBA' : ¬ Set.range B.f ⊆ Set.range A.flip.f := by rwa [A.range_flip]
    rcases ray_image_upper A.flip B hBA' hh'_eq hh'_cont hh'_inj (by rw [hW']) ha with
      ⟨hm, d, himg⟩ | ⟨hant, d, himg⟩
    · have h1 := glue_one_ray A.flip B hW' (fun t ht => hh'_eq t (by rwa [hW']))
        (by rwa [hW'] at hh'_cont) hm himg
      simpa [A.range_flip] using h1
    · have hW'' : A.flip.f ⁻¹' Set.range B.flip.f = Ioi (-b) := by rw [B.range_flip, hW']
      have h1 := glue_one_ray A.flip B.flip hW''
        (h := fun t => -h' t)
        (fun t ht => by simp [Arc.flip, hh'_eq t (by rwa [hW'])])
        (by rw [hW'] at hh'_cont; exact hh'_cont.neg)
        (fun x hx y hy hxy => neg_lt_neg (hant hx hy hxy))
        (by
          ext y
          constructor
          · rintro ⟨t, ht, rfl⟩
            have : h' t ∈ h' '' Ioi (-b) := ⟨t, ht, rfl⟩
            rw [himg] at this
            change -h' t < -d
            linarith [mem_Ioi.mp this]
          · intro hy
            have : -y ∈ Ioi d := by change d < -y; linarith [mem_Iio.mp hy]
            rw [← himg] at this
            obtain ⟨t, ht, hty⟩ := this
            exact ⟨t, ht, by linarith⟩)
      simpa [A.range_flip, B.range_flip] using h1
  · -- Two disjoint rays W = Iio b ∪ Ioi a with b ≤ a -> Circle!
    right
    have ha : a ∉ A.f ⁻¹' Set.range B.f := by
      rw [hW]; rintro (h1 | h2) <;> [exact not_lt.mpr hba h1; exact lt_irrefl a h2]
    have hb : b ∉ A.f ⁻¹' Set.range B.f := by
      rw [hW]; rintro (h1 | h2) <;> [exact lt_irrefl b h1; exact not_lt.mpr hba h2]
    have hsubR : Ioi a ⊆ A.f ⁻¹' Set.range B.f := by rw [hW]; exact subset_union_right
    have hsubL : Iio b ⊆ A.f ⁻¹' Set.range B.f := by rw [hW]; exact subset_union_left
    have finish (B' : Arc M) (h' : ℝ → ℝ)
        (hW' : A.f ⁻¹' Set.range B'.f = Iio b ∪ Ioi a)
        (hh'_eq : ∀ t ∈ Iio b ∪ Ioi a, B'.f (h' t) = A.f t)
        (hh'_cont : ContinuousOn h' (Iio b ∪ Ioi a))
        (hh'_inj : Set.InjOn h' (Iio b ∪ Ioi a))
        (hBA' : ¬ Set.range B'.f ⊆ Set.range A.f)
        (hmR : StrictMonoOn h' (Ioi a)) (d₁ : ℝ) (himgR : h' '' Ioi a = Iio d₁) :
        Nonempty (M ≃ₜ Circle) := by
      -- Analyze h' on Iio b by flipping A: let k(t) = h'(-t) on Ioi (-b)
      have hcontL : ContinuousOn h' (Iio b) := hh'_cont.mono subset_union_left
      have hinjL : Set.InjOn h' (Iio b) := hh'_inj.mono subset_union_left
      have hnb_b : ¬ BddAbove (h' '' Iio b) → False → False := fun _ h => h
      have hmonoL : StrictMonoOn h' (Iio b) := by
        rcases strictMono_or_strictAnti_on_ordConnected ordConnected_Iio hcontL hinjL with hm | hant
        · exact hm
        · exfalso
          -- If h' is StrictAntiOn Iio b, its image cannot be bounded below (by T2 at b^-),
          -- so h' '' Iio b contains arbitrarily negative numbers, intersecting h' '' Ioi a = Iio d₁!
          have hnb : ¬ BddBelow (h' '' Iio b) := by
            intro hbdd
            have htend := tendsto_sInf_of_strictAntiOn_Iio hant hbdd
            have h1 : Tendsto (fun t => B'.f (h' t)) (𝓝[<] b) (𝓝 (B'.f (sInf (h' '' Iio b)))) :=
              (B'.openEmb.continuous.tendsto _).comp htend
            have h2 : Tendsto A.f (𝓝[<] b) (𝓝 (A.f b)) :=
              (A.openEmb.continuous.tendsto b).mono_left nhdsWithin_le_nhds
            have hEq : (fun t => B'.f (h' t)) =ᶠ[𝓝[<] b] A.f := by
              filter_upwards [self_mem_nhdsWithin] with t ht
              exact hh'_eq t (Or.inl ht)
            have hb_in : b ∈ A.f ⁻¹' Set.range B'.f :=
              ⟨sInf (h' '' Iio b), (tendsto_nhds_unique h2 (h1.congr' hEq)).symm⟩
            rw [hW'] at hb_in
            rcases hb_in with h1 | h2
            · exact lt_irrefl b h1
            · exact not_lt.mpr hba h2
          have hnot : ¬ ∀ y ∈ h' '' Iio b, d₁ ≤ y := fun hle => hnb ⟨d₁, hle⟩
          push Not at hnot
          obtain ⟨y, ⟨tL, htL, rfl⟩, hy⟩ := hnot
          have hyR : h' tL ∈ h' '' Ioi a := by rw [himgR]; exact hy
          obtain ⟨tR, htR, heq⟩ := hyR
          have : tR = tL := hh'_inj (Or.inr htR) (Or.inl htL) heq
          linarith [mem_Ioi.mp htR, mem_Iio.mp htL]
      -- Since h' is StrictMonoOn Iio b, h' '' Iio b is disjoint from Iio d₁, hence BddBelow by d₁!
      have hbbL : BddBelow (h' '' Iio b) := by
        refine ⟨d₁, ?_⟩
        rintro y ⟨tL, htL, rfl⟩
        by_contra hlt
        push Not at hlt
        have hyR : h' tL ∈ h' '' Ioi a := by rw [himgR]; exact hlt
        obtain ⟨tR, htR, heq⟩ := hyR
        have : tR = tL := hh'_inj (Or.inr htR) (Or.inl htL) heq
        linarith [mem_Ioi.mp htR, mem_Iio.mp htL]
      have hnaL : ¬ BddAbove (h' '' Iio b) := by
        intro hbaL
        -- If bounded above, h'(t) -> sSup as t -> b^-, contradicting b ∉ W'!
        set L := sSup (h' '' Iio b)
        have htend : Tendsto h' (𝓝[<] b) (𝓝 L) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          have hneL : (h' '' Iio b).Nonempty := ⟨h' (b - 1), b - 1, mem_Iio.mpr (by linarith), rfl⟩
          obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hneL (by linarith : L - ε < L)
          filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht
          have hleL : h' t ≤ L := le_csSup hbaL ⟨t, ht.2, rfl⟩
          have hgt' : h' t₀ < h' t := hmonoL ht₀ ht.2 ht.1
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩
        have h1 : Tendsto (fun t => B'.f (h' t)) (𝓝[<] b) (𝓝 (B'.f L)) :=
          (B'.openEmb.continuous.tendsto _).comp htend
        have h2 : Tendsto A.f (𝓝[<] b) (𝓝 (A.f b)) :=
          (A.openEmb.continuous.tendsto b).mono_left nhdsWithin_le_nhds
        have hEq : (fun t => B'.f (h' t)) =ᶠ[𝓝[<] b] A.f := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact hh'_eq t (Or.inl ht)
        have hb_in : b ∈ A.f ⁻¹' Set.range B'.f :=
          ⟨L, (tendsto_nhds_unique h2 (h1.congr' hEq)).symm⟩
        rw [hW'] at hb_in
        rcases hb_in with h1 | h2
        · exact lt_irrefl b h1
        · exact not_lt.mpr hba h2
      set d₂ := sInf (h' '' Iio b)
      have hd12 : d₁ ≤ d₂ := le_csInf ⟨h' (b - 1), b - 1, mem_Iio.mpr (by linarith), rfl⟩ (by
          rintro y ⟨tL, htL, rfl⟩
          by_contra hlt
          push Not at hlt
          have hyR : h' tL ∈ h' '' Ioi a := by rw [himgR]; exact hlt
          obtain ⟨tR, htR, heq⟩ := hyR
          have : tR = tL := hh'_inj (Or.inr htR) (Or.inl htL) heq
          linarith [mem_Ioi.mp htR, mem_Iio.mp htL])
      have himgL : h' '' Iio b = Ioi d₂ := by
        have hneL : (h' '' Iio b).Nonempty := ⟨h' (b - 1), b - 1, mem_Iio.mpr (by linarith), rfl⟩
        ext y
        constructor
        · rintro ⟨t, ht, rfl⟩
          have hlt : h' (t - 1) < h' t := hmonoL (by change t - 1 < b; linarith [mem_Iio.mp ht]) ht (by linarith)
          exact lt_of_le_of_lt (csInf_le hbbL ⟨t - 1, by change t - 1 < b; linarith [mem_Iio.mp ht], rfl⟩) hlt
        · intro hy
          obtain ⟨_, ⟨u, hu, rfl⟩, huy⟩ := exists_lt_of_csInf_lt hneL hy
          have hnot : ¬ ∀ z ∈ h' '' Iio b, z ≤ y := fun hle => hnaL ⟨y, hle⟩
          push Not at hnot
          obtain ⟨_, ⟨v, hv, rfl⟩, hyv⟩ := hnot
          have huv : u < v := by
            by_contra hge
            push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hlt
            · linarith
            · have := hmonoL hv hu hlt; linarith
          have hsub : Icc u v ⊆ Iio b := fun z hz => lt_of_le_of_lt hz.2 hv
          obtain ⟨t, ht, hty⟩ := intermediate_value_Icc huv.le (hcontL.mono hsub) ⟨huy.le, hyv.le⟩
          exact ⟨t, hsub ht, hty⟩
      exact glue_two_rays_circle A B' hba hd12 hW' hh'_eq hmR himgR hmonoL himgL
    rcases ray_image_upper A B hBA hh_eq hh_cont hh_inj hsubR ha with
      ⟨hmR, d₁, himgR⟩ | ⟨hantR, d₁, himgR⟩
    · exact finish B h hW (fun t ht => hh_eq t (by rwa [hW])) (by rwa [hW] at hh_cont)
        (by rwa [hW] at hh_inj) hBA hmR d₁ himgR
    · refine finish B.flip (fun t => -h t) (by rw [B.range_flip, hW])
        (fun t ht => by simp [Arc.flip, hh_eq t (by rwa [hW])])
        (by rw [hW] at hh_cont; exact hh_cont.neg)
        (fun t₁ ht₁ t₂ ht₂ he => hh_inj (by rwa [hW]) (by rwa [hW]) (neg_inj.mp he))
        (by rwa [B.range_flip])
        (fun x hx y hy hxy => neg_lt_neg (hantR hx hy hxy)) (-d₁) ?_
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        have : h t ∈ h '' Ioi a := ⟨t, ht, rfl⟩
        rw [himgR] at this
        change -h t < -d₁
        linarith [mem_Ioi.mp this]
      · intro hy
        have : -y ∈ Ioi d₁ := by change d₁ < -y; linarith [mem_Iio.mp hy]
        rw [← himgR] at this
        obtain ⟨t, ht, hty⟩ := this
        exact ⟨t, ht, by linarith⟩

/-! ### Part 4: Induction on a finite open-arc cover of compact connected `M` -/

private lemma cover_induction {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] :
    ∀ n : ℕ, ∀ l : List (Arc M), l.length ≤ n →
      (∀ x : M, ∃ A ∈ l, x ∈ Set.range A.f) → Nonempty (M ≃ₜ Circle) := by
  intro n
  induction n with
  | zero =>
    intro l hlen hcov
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hl
    obtain ⟨x⟩ := ‹ConnectedSpace M›.toNonempty
    obtain ⟨A, hA, _⟩ := hcov x
    exact absurd hA (by simp)
  | succ n ih =>
    intro l hlen hcov
    -- If removing some element still covers M, recurse!
    by_cases hred : ∃ i : Fin l.length,
        ∀ x : M, ∃ j : Fin l.length, j ≠ i ∧ x ∈ Set.range (l[j.1]).f
    · obtain ⟨i, hi⟩ := hred
      let l' := l.eraseIdx i.1
      have hlen' : l'.length ≤ n := by
        dsimp [l']
        rw [List.length_eraseIdx_of_lt i.2]
        omega
      refine ih l' hlen' fun x => ?_
      obtain ⟨j, hji, hxj⟩ := hi x
      have hj_ne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · refine ⟨l'[j.1]'(by rw [List.length_eraseIdx_of_lt i.2]; omega),
          List.getElem_mem _, ?_⟩
        simpa [l', List.getElem_eraseIdx, hlt] using hxj
      · refine ⟨l'[j.1 - 1]'(by rw [List.length_eraseIdx_of_lt i.2]; omega),
          List.getElem_mem _, ?_⟩
        have hnot : ¬ j.1 - 1 < i.1 := by omega
        have hstep : j.1 - 1 + 1 = j.1 := by omega
        simpa [l', List.getElem_eraseIdx, hnot, hstep] using hxj
    · -- No single arc is redundant!
      cases l with
      | nil =>
        obtain ⟨x⟩ := ‹ConnectedSpace M›.toNonempty
        obtain ⟨A, hA, _⟩ := hcov x
        exact absurd hA (by simp)
      | cons A rest =>
        cases rest with
        | nil =>
          -- Single arc covers M => ℝ ≃ₜ M, contradicting CompactSpace M!
          exfalso
          have hsurj : Function.Surjective A.f := fun x => by
            obtain ⟨B, hB, hxB⟩ := hcov x
            simp only [List.mem_singleton] at hB
            subst hB
            exact hxB
          have hcomp : IsCompact (Set.univ : Set ℝ) := by
            have hhomeo : ℝ ≃ₜ M := A.openEmb.toHomeomorphOfSurjective hsurj
            have h1 : IsCompact (hhomeo.symm '' (Set.univ : Set M)) :=
              isCompact_univ.image hhomeo.symm.continuous
            rwa [Set.image_univ, hhomeo.symm.surjective.range_eq] at h1
          obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
          have h1 : |C| + 1 ∈ Metric.closedBall (0 : ℝ) C := hC (mem_univ _)
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
          have h2 : |C| + 1 ≤ abs (|C| + 1) := le_abs_self _
          have h3 : C ≤ |C| := le_abs_self _
          linarith
        | cons B rest' =>
          -- Irredundant cover of size >= 2: range A.f must intersect range of some C ∈ B :: rest'!
          have hno_sub (i j : Fin (A :: B :: rest').length) (hij : i ≠ j) :
              ¬ Set.range ((A :: B :: rest')[i.1]).f ⊆ Set.range ((A :: B :: rest')[j.1]).f := by
            intro hsub
            apply hred
            refine ⟨i, fun x => ?_⟩
            obtain ⟨C, hC, hxC⟩ := hcov x
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hC
            by_cases hki : (⟨k, hk⟩ : Fin _) = i
            · exact ⟨j, hij.symm, hsub (hki ▸ hxC)⟩
            · exact ⟨⟨k, hk⟩, hki, hxC⟩
          set U := Set.range A.f
          set V := ⋃ C ∈ (B :: rest'), Set.range C.f
          have hU_open : IsOpen U := A.openEmb.isOpen_range
          have hV_open : IsOpen V := isOpen_biUnion fun C _ => C.openEmb.isOpen_range
          have hU_ne : U.Nonempty := ⟨A.f 0, 0, rfl⟩
          have hV_ne : V.Nonempty := ⟨B.f 0, mem_biUnion List.mem_cons_self ⟨0, rfl⟩⟩
          have hUV_univ : U ∪ V = Set.univ := by
            ext x
            simp only [mem_union, mem_univ, iff_true, U, V, mem_iUnion]
            obtain ⟨C, hC, hxC⟩ := hcov x
            rcases List.mem_cons.mp hC with rfl | hCr
            · exact Or.inl hxC
            · exact Or.inr ⟨C, hCr, hxC⟩
          have hUV_inter : (U ∩ V).Nonempty := by
            by_contra hdisj
            rw [Set.not_nonempty_iff_eq_empty] at hdisj
            have hU_cl : IsClosed U := by
              have : U = Vᶜ := by
                ext x
                constructor
                · intro hxU hxV
                  exact Set.notMem_empty x (hdisj ▸ ⟨hxU, hxV⟩)
                · intro hxV
                  have : x ∈ U ∪ V := by rw [hUV_univ]; trivial
                  exact this.resolve_right hxV
              rw [this]
              exact hV_open.isClosed_compl
            have hU_univ : U = Set.univ :=
              (isClopen_iff.mp ⟨hU_cl, hU_open⟩).resolve_left hU_ne.ne_empty
            have : Set.range B.f ⊆ Set.range A.f := by
              intro x _; rw [show Set.range A.f = Set.univ from hU_univ]; trivial
            exact hno_sub ⟨1, by simp⟩ ⟨0, by simp⟩ (by intro h; simp at h) this
          obtain ⟨x₀, hxU, hxV⟩ := hUV_inter
          obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hxV
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hC
          let idx0 : Fin (A :: B :: rest').length := ⟨0, by simp⟩
          let idxk : Fin (A :: B :: rest').length := ⟨k + 1, Nat.succ_lt_succ hk⟩
          have hne_idx : idx0 ≠ idxk := by intro h; have := congrArg Fin.val h; simp [idx0, idxk] at this
          have hAC : ¬ Set.range A.f ⊆ Set.range ((B :: rest')[k]).f := hno_sub idx0 idxk hne_idx
          have hCA : ¬ Set.range ((B :: rest')[k]).f ⊆ Set.range A.f := hno_sub idxk idx0 hne_idx.symm
          rcases gale_glue A ((B :: rest')[k]) ⟨x₀, hxU, hxC⟩ hAC hCA with ⟨G, hG⟩ | hcirc
          · let l' := G :: (B :: rest').eraseIdx k
            have hlen' : l'.length ≤ n := by
              dsimp [l']
              rw [List.length_eraseIdx_of_lt hk]
              simp only [List.length_cons] at hlen ⊢
              omega
            refine ih l' hlen' fun x => ?_
            obtain ⟨D, hD, hxD⟩ := hcov x
            rcases List.mem_cons.mp hD with rfl | hDr
            · exact ⟨G, List.mem_cons_self, by rw [hG]; exact Or.inl hxD⟩
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hDr
              by_cases hjk : j = k
              · subst hjk
                exact ⟨G, List.mem_cons_self, by rw [hG]; exact Or.inr hxD⟩
              · rcases lt_or_gt_of_ne hjk with hlt | hgt
                · refine ⟨((B :: rest').eraseIdx k)[j]'(by rw [List.length_eraseIdx_of_lt hk]; omega),
                    List.mem_cons_of_mem _ (List.getElem_mem _), ?_⟩
                  simpa [List.getElem_eraseIdx, hlt] using hxD
                · refine ⟨((B :: rest').eraseIdx k)[j - 1]'(by rw [List.length_eraseIdx_of_lt hk]; omega),
                    List.mem_cons_of_mem _ (List.getElem_mem _), ?_⟩
                  have hnot : ¬ j - 1 < k := by omega
                  have hst : j - 1 + 1 = j := by omega
                  simpa [List.getElem_eraseIdx, hnot, hst] using hxD
          · exact hcirc

theorem h1_proof : OMA.R_mo_424953_R1_H3_R1.H1 := by
  intro M _ _ _ _ _ _
  classical
  have hcov : (Set.univ : Set M) ⊆ ⋃ x : M, Set.range (exists_arc_mem x).choose.f := by
    intro x _
    exact mem_iUnion.mpr ⟨x, (exists_arc_mem x).choose_spec⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => Set.range (exists_arc_mem x).choose.f)
    (fun x => (exists_arc_mem x).choose.openEmb.isOpen_range) hcov
  let l : List (Arc M) := t.toList.map fun x => (exists_arc_mem x).choose
  refine cover_induction l.length l le_rfl fun x => ?_
  have hx := ht (mem_univ x)
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
  exact ⟨(exists_arc_mem y).choose, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩, hxy⟩

end MO424953H1

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1.H1 :=
  MO424953H1.h1_proof
