import OMAStatements.S_mo_161243

open OMA.S_mo_161243 Filter Topology Set
open scoped RealInnerProductSpace

namespace OMA.P_mo_161243

section Linear

variable {ξ : Type} [NormedAddCommGroup ξ] [InnerProductSpace ℝ ξ]

theorem skew {J : ξ →L[ℝ] ξ} (hJ : IsCompatible J) (x y : ξ) : ⟪J x, y⟫ = -⟪x, J y⟫ := by
  have h := hJ.2 x (J y)
  rw [hJ.1, inner_neg_right] at h
  linarith

theorem skew' {J : ξ →L[ℝ] ξ} (hJ : IsCompatible J) (x : ξ) : ⟪x, J x⟫ = 0 := by
  have h := skew hJ x x
  rw [real_inner_comm] at h
  linarith

/-- the explicit variation taking `v` to `w` -/
theorem variation {J : ξ →L[ℝ] ξ} (hJ : IsCompatible J) (v w : ξ) (hv : v ≠ 0) :
    ∃ Y, IsVariation J Y ∧ Y v = w := by
  have hr : ⟪v, v⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  set r : ℝ := ⟪v, v⟫⁻¹ with hrdef
  have hr1 : r * ⟪v, v⟫ = 1 := inv_mul_cancel₀ hr
  let R (a b : ξ) : ξ →L[ℝ] ξ := (innerSL ℝ a).smulRight b
  have hR : ∀ a b x, R a b x = ⟪a, x⟫ • b := fun a b x => rfl
  let Y : ξ →L[ℝ] ξ := r • (R v w + R w v + (R v (J w)).comp J + (R w (J v)).comp J)
    - (r ^ 2 * ⟪w, v⟫) • (R v v + (R v (J v)).comp J)
    - (r ^ 2 * ⟪w, J v⟫) • (R v (J v) + R (J v) v)
  have hY : ∀ x, Y x = r • (⟪v, x⟫ • w + ⟪w, x⟫ • v + ⟪v, J x⟫ • J w + ⟪w, J x⟫ • J v)
    - (r ^ 2 * ⟪w, v⟫) • (⟪v, x⟫ • v + ⟪v, J x⟫ • J v)
    - (r ^ 2 * ⟪w, J v⟫) • (⟪v, x⟫ • J v + ⟪J v, x⟫ • v) := fun x => rfl
  refine ⟨Y, ⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [hY, hY]
    simp only [map_sub, map_add, map_smul, hJ.1, hJ.2, inner_neg_right, skew hJ v x]
    module
  · intro x y
    rw [hY, hY]
    simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have e1 : ⟪x, J w⟫ = -⟪w, J x⟫ := by
      rw [real_inner_comm, skew hJ]
    have e2 : ⟪x, J v⟫ = -⟪v, J x⟫ := by
      rw [real_inner_comm, skew hJ]
    rw [e1, e2, skew hJ w y, skew hJ v y, skew hJ v x, real_inner_comm x w, real_inner_comm x v]
    ring
  · rw [hY, skew' hJ v, skew hJ v v, skew' hJ v]
    have e : r ^ 2 * ⟪v, v⟫ = r := by
      rw [pow_two, mul_assoc, hr1, mul_one]
    have : r • (⟪v, v⟫ • w + ⟪w, v⟫ • v + (0 : ℝ) • J w + ⟪w, J v⟫ • J v)
        - (r ^ 2 * ⟪w, v⟫) • (⟪v, v⟫ • v + (0 : ℝ) • J v)
        - (r ^ 2 * ⟪w, J v⟫) • (⟪v, v⟫ • J v + (-(0 : ℝ)) • v)
        = (r * ⟪v, v⟫) • w + ((r - r ^ 2 * ⟪v, v⟫) * ⟪w, v⟫) • v
          + ((r - r ^ 2 * ⟪v, v⟫) * ⟪w, J v⟫) • J v := by
      module
    rw [this, hr1, e]
    simp

theorem pointwise (J : ξ →L[ℝ] ξ) (hJ : IsCompatible J) (w : ℝ × ℝ × ξ) :
    (w.2.2 ≠ 0 → {u | ∃ Y, IsVariation J Y ∧ extend Y w = u} = {u | u.1 = 0 ∧ u.2.1 = 0}) ∧
    (w.2.2 = 0 → {u | ∃ Y, IsVariation J Y ∧ extend Y w = u} = {0}) := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · ext ⟨a, b, u⟩
    constructor
    · rintro ⟨Y, _, hY⟩
      rw [← hY]
      exact ⟨rfl, rfl⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨Y, hY, hYv⟩ := variation hJ w.2.2 u hw
      refine ⟨Y, hY, ?_⟩
      change ((0 : ℝ), (0 : ℝ), Y w.2.2) = (a, b, u)
      have ha' : a = 0 := ha
      have hb' : b = 0 := hb
      rw [hYv, ha', hb']
  · ext u
    constructor
    · rintro ⟨Y, _, hY⟩
      rw [← hY]
      change ((0 : ℝ), (0 : ℝ), Y w.2.2) = 0
      rw [hw, map_zero]
      rfl
    · intro hu
      have hu' : u = 0 := hu
      refine ⟨0, ⟨fun x => by simp, fun x y => by simp⟩, ?_⟩
      rw [hu']
      rfl

end Linear

section Global

variable {Q : Type} [MetricSpace Q]

/-- near an end of the cylinder the projected slice stays away from the point -/
theorem tail (l : Filter ℝ) (f : ℝ × UnitAddCircle → Q) (γ : UnitAddCircle → Q)
    (hγ : Continuous γ) (h : TendstoUniformly (fun s t => f (s, t)) γ l) (t₀ : UnitAddCircle)
    (q₀ : Q) (hne : γ t₀ ≠ q₀) :
    ∃ N ∈ 𝓝 (t₀, q₀), ∀ᶠ s in l, ∀ t, (t, f (s, t)) ∉ N := by
  have hd : 0 < dist (γ t₀) q₀ := dist_pos.2 hne
  set ε := dist (γ t₀) q₀ / 3 with hε
  have hε0 : 0 < ε := by positivity
  have h1 : ∀ᶠ t in 𝓝 t₀, dist (γ t) (γ t₀) < ε :=
    Metric.continuousAt_iff'.1 hγ.continuousAt ε hε0
  refine ⟨{t | dist (γ t) (γ t₀) < ε} ×ˢ Metric.ball q₀ ε,
    prod_mem_nhds h1 (Metric.ball_mem_nhds _ hε0), ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.1 h ε hε0] with s hs t ht
  have a1 : dist (γ t) (γ t₀) < ε := ht.1
  have a2 : dist (f (s, t)) q₀ < ε := ht.2
  have a3 := hs t
  have a4 := dist_triangle4 (γ t₀) (γ t) (f (s, t)) q₀
  rw [dist_comm (γ t₀) (γ t)] at a4
  have a5 : dist (γ t₀) q₀ = 3 * ε := by
    rw [hε]
    ring
  linarith

/-- points of the cylinder whose image is close to `(t₀, q₀)` are close to `(s₀, t₀)` -/
theorem localize (f : ℝ × UnitAddCircle → Q) (γp γm : UnitAddCircle → Q) (s₀ : ℝ)
    (t₀ : UnitAddCircle) (hf : Continuous f) (hp : Continuous γp) (hm : Continuous γm)
    (hfp : TendstoUniformly (fun s t => f (s, t)) γp atTop)
    (hfm : TendstoUniformly (fun s t => f (s, t)) γm atBot)
    (hinj : ∀ s, s ≠ s₀ → f (s, t₀) ≠ f (s₀, t₀)) (hp0 : γp t₀ ≠ f (s₀, t₀))
    (hm0 : γm t₀ ≠ f (s₀, t₀)) (O : Set (ℝ × UnitAddCircle)) (hO : IsOpen O)
    (hz : (s₀, t₀) ∈ O) :
    ∃ N ∈ 𝓝 (t₀, f (s₀, t₀)), ∀ z, (z.2, f z) ∈ N → z ∈ O := by
  obtain ⟨N₁, hN₁, h1⟩ := tail atTop f γp hp hfp t₀ _ hp0
  obtain ⟨N₂, hN₂, h2⟩ := tail atBot f γm hm hfm t₀ _ hm0
  obtain ⟨R, hR⟩ := eventually_atTop.1 h1
  obtain ⟨R', hR'⟩ := eventually_atBot.1 h2
  let K : Set (ℝ × UnitAddCircle) := (Icc R' R ×ˢ univ) ∩ Oᶜ
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_univ).inter_right hO.isClosed_compl
  have hg : Continuous fun z : ℝ × UnitAddCircle => (z.2, f z) := continuous_snd.prodMk hf
  have hcl := (hK.image hg).isClosed
  have hnot : (t₀, f (s₀, t₀)) ∉ (fun z : ℝ × UnitAddCircle => (z.2, f z)) '' K := by
    rintro ⟨⟨s, t⟩, hzK, hzz⟩
    have e1 : t = t₀ := congrArg Prod.fst hzz
    have e2 : f (s, t) = f (s₀, t₀) := congrArg Prod.snd hzz
    subst e1
    by_cases hs : s = s₀
    · subst hs
      exact hzK.2 hz
    · exact hinj s hs e2
  refine ⟨N₁ ∩ N₂ ∩ ((fun z : ℝ × UnitAddCircle => (z.2, f z)) '' K)ᶜ,
    inter_mem (inter_mem hN₁ hN₂) (hcl.isOpen_compl.mem_nhds hnot), ?_⟩
  rintro ⟨s, t⟩ ⟨⟨a1, a2⟩, a3⟩
  by_contra hzO
  apply a3
  refine ⟨(s, t), ⟨⟨⟨?_, ?_⟩, mem_univ _⟩, hzO⟩, rfl⟩
  · by_contra hlt
    exact hR' s (le_of_lt (lt_of_not_ge hlt)) t a2
  · by_contra hlt
    exact hR s (le_of_lt (lt_of_not_ge hlt)) t a1

theorem global (ξ Q : Type) [NormedAddCommGroup ξ] [InnerProductSpace ℝ ξ] [MetricSpace Q]
      (J : ξ →L[ℝ] ξ) (f : ℝ × UnitAddCircle → Q) (γp γm : UnitAddCircle → Q)
      (v η : ℝ × UnitAddCircle → ξ) (s₀ : ℝ) (t₀ : UnitAddCircle)
      (hJ : IsCompatible J) (hf : Continuous f) (hv : Continuous v) (hη : Continuous η)
      (hp : Continuous γp) (hm : Continuous γm)
      (hfp : TendstoUniformly (fun s t => f (s, t)) γp atTop)
      (hfm : TendstoUniformly (fun s t => f (s, t)) γm atBot)
      (hv0 : v (s₀, t₀) ≠ 0) (hη0 : η (s₀, t₀) ≠ 0)
      (hinj : ∀ s, s ≠ s₀ → f (s, t₀) ≠ f (s₀, t₀)) (hp0 : γp t₀ ≠ f (s₀, t₀))
      (hm0 : γm t₀ ≠ f (s₀, t₀)) :
      ∃ (Y₀ : ξ →L[ℝ] ξ) (N : Set (UnitAddCircle × Q)),
        IsVariation J Y₀ ∧ N ∈ 𝓝 (t₀, f (s₀, t₀)) ∧
        (∃ χ : UnitAddCircle × Q → ℝ, Continuous χ ∧ (∀ q, 0 ≤ χ q) ∧
          Function.support χ ⊆ N ∧ 0 < χ (t₀, f (s₀, t₀))) ∧
        ∀ χ : UnitAddCircle × Q → ℝ, Continuous χ → (∀ q, 0 ≤ χ q) →
          Function.support χ ⊆ N → 0 < χ (t₀, f (s₀, t₀)) →
          0 < ∫ z : ℝ × UnitAddCircle, ⟪η z, (χ (z.2, f z) • Y₀) (v z)⟫ := by
  obtain ⟨Y₀, hY₀, hYv⟩ := variation hJ (v (s₀, t₀)) (η (s₀, t₀)) hv0
  have hpc : Continuous fun z => ⟪η z, Y₀ (v z)⟫ := hη.inner (Y₀.continuous.comp hv)
  have hpos0 : 0 < ⟪η (s₀, t₀), Y₀ (v (s₀, t₀))⟫ := by
    rw [hYv, real_inner_self_eq_norm_sq]
    positivity
  let O : Set (ℝ × UnitAddCircle) := {z | 0 < ⟪η z, Y₀ (v z)⟫} ∩ {z | |z.1| < |s₀| + 1}
  have hO : IsOpen O := (isOpen_lt continuous_const hpc).inter
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const)
  have hzO : (s₀, t₀) ∈ O := ⟨hpos0, by
    change |s₀| < |s₀| + 1
    linarith⟩
  obtain ⟨N, hN, hNO⟩ := localize f γp γm s₀ t₀ hf hp hm hfp hfm hinj hp0 hm0 O hO hzO
  refine ⟨Y₀, N, hY₀, hN, ?_, ?_⟩
  · obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨fun q => max 0 (ε - dist q (t₀, f (s₀, t₀))), by fun_prop,
      fun q => le_max_left _ _, ?_, ?_⟩
    · intro q hq
      apply hb
      rw [Metric.mem_ball]
      by_contra hge
      apply hq
      exact max_eq_left (by linarith [not_lt.1 hge])
    · change 0 < max 0 (ε - dist (t₀, f (s₀, t₀)) (t₀, f (s₀, t₀)))
      rw [dist_self, sub_zero]
      exact lt_max_of_lt_right hε
  · intro χ hχ hχ0 hsupp hχp
    have hrew : ∀ z, ⟪η z, (χ (z.2, f z) • Y₀) (v z)⟫ = χ (z.2, f z) * ⟪η z, Y₀ (v z)⟫ := by
      intro z
      change ⟪η z, χ (z.2, f z) • Y₀ (v z)⟫ = _
      rw [inner_smul_right]
    simp only [hrew]
    have hmem : ∀ z, χ (z.2, f z) ≠ 0 → z ∈ O := fun z hz => hNO z (hsupp hz)
    have hcont : Continuous fun z : ℝ × UnitAddCircle => χ (z.2, f z) * ⟪η z, Y₀ (v z)⟫ :=
      (hχ.comp (continuous_snd.prodMk hf)).mul hpc
    refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero ?_ ?_
      (x := (s₀, t₀)) (mul_pos hχp hpos0).ne'
    · apply HasCompactSupport.intro
        ((isCompact_Icc (a := -(|s₀| + 1)) (b := |s₀| + 1)).prod
          (isCompact_univ (X := UnitAddCircle)))
      intro z hz
      by_contra hne
      have hz2 := hmem z (left_ne_zero_of_mul hne)
      have hz3 : |z.1| < |s₀| + 1 := hz2.2
      exact hz ⟨⟨(abs_lt.1 hz3).1.le, (abs_lt.1 hz3).2.le⟩, mem_univ _⟩
    · intro z
      change 0 ≤ χ (z.2, f z) * ⟪η z, Y₀ (v z)⟫
      by_cases hz : χ (z.2, f z) = 0
      · rw [hz, zero_mul]
      · have h3 : 0 < ⟪η z, Y₀ (v z)⟫ := (hmem z hz).1
        exact mul_nonneg (hχ0 _) h3.le

end Global

end OMA.P_mo_161243

theorem OMA.solution : type_of% @OMA.S_mo_161243.main := by
  refine ⟨?_, ?_⟩
  · intro ξ _ _ J hJ w
    exact OMA.P_mo_161243.pointwise J hJ w
  · intro ξ Q _ _ _ J f γp γm v η s₀ t₀ hJ hf hv hη hp hm hfp hfm hv0 hη0 hinj hp0 hm0
    exact OMA.P_mo_161243.global ξ Q J f γp γm v η s₀ t₀ hJ hf hv hη hp hm hfp hfm hv0 hη0
      hinj hp0 hm0
