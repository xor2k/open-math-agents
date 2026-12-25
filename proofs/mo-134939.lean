import OMAStatements.S_mo_134939

open OMA.S_mo_134939

namespace OMA.P134939

open Filter Topology

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem flow (B : V →L[ℂ] V →L[ℂ] V) (L : V →L[ℂ] V) (c : V) (x : ℂ → V) (t₀ lam s : ℂ)
    (h : SolvesAt B L c x (t₀ + lam * s)) :
    SolvesAt B (lam • L) (lam ^ 2 • c) (rescale lam t₀ x) s := by
  unfold SolvesAt at *
  have h1 : HasDerivAt (fun s : ℂ => t₀ + lam * s) lam s := by
    simpa using ((hasDerivAt_id s).const_mul lam).const_add t₀
  have h2 := (HasDerivAt.scomp s h h1).const_smul lam
  refine h2.congr_deriv ?_
  simp only [rescale, map_smul, smul_add, smul_smul, ContinuousLinearMap.smul_apply, pow_two]

theorem deriv_inv (a : V) (s : ℂ) (hs : s ≠ 0) : HasDerivAt (fun s : ℂ => s⁻¹ • a) ((-(s ^ 2)⁻¹) • a) s :=
  (hasDerivAt_inv hs).smul_const a

theorem fixed (B : V →L[ℂ] V →L[ℂ] V) (x : ℂ → V) :
    ((∀ s, s ≠ 0 → SolvesAt B 0 0 x s) ∧ ∀ lam s, lam ≠ 0 → s ≠ 0 → rescale lam 0 x s = x s) ↔
        ∃ a : V, a + B a a = 0 ∧ ∀ s, s ≠ 0 → x s = s⁻¹ • a := by
  constructor
  · rintro ⟨h1, h2⟩
    have e : ∀ s, s ≠ 0 → x s = s⁻¹ • x 1 := by
      intro s hs
      have := h2 s 1 hs one_ne_zero
      simp only [rescale, zero_add, mul_one] at this
      rw [← this, inv_smul_smul₀ hs]
    refine ⟨x 1, ?_, e⟩
    have h3 : HasDerivAt x (B (x 1) (x 1) + (0 : V →L[ℂ] V) (x 1) + 0) 1 := h1 1 one_ne_zero
    have h4 : HasDerivAt x ((-((1 : ℂ) ^ 2)⁻¹) • x 1) 1 := by
      refine (deriv_inv (x 1) 1 one_ne_zero).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with s hs using e s hs
    have h5 := h3.unique h4
    simp at h5
    rw [h5]; simp
  · rintro ⟨a, ha, hx⟩
    have hB : B a a = -a := (neg_eq_of_add_eq_zero_right ha).symm
    constructor
    · intro s hs
      unfold SolvesAt
      have h4 : HasDerivAt x ((-(s ^ 2)⁻¹) • a) s := by
        refine (deriv_inv a s hs).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds hs] with u hu using hx u hu
      refine h4.congr_deriv ?_
      rw [hx s hs]
      simp only [map_smul, ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, add_zero, smul_zero, hB, smul_neg,
        neg_smul, smul_smul, pow_two, mul_inv]
    · intro lam s hl hs
      simp only [rescale, zero_add]
      rw [hx _ (mul_ne_zero hl hs), hx s hs, smul_smul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hl, one_mul]

theorem limit [CompleteSpace V] (B : V →L[ℂ] V →L[ℂ] V) (L : V →L[ℂ] V) (c : V) (x : ℂ → V) (t₀ : ℂ)
    (hx : ∀ᶠ t in 𝓝[≠] t₀, SolvesAt B L c x t) (hM : ∃ M : ℝ, ∀ᶠ t in 𝓝[≠] t₀, ‖x t‖ ≤ M / ‖t - t₀‖) :
    ∃ a : V, a + B a a = 0 ∧
      (∀ s, s ≠ 0 → Tendsto (fun lam => rescale lam t₀ x s) (𝓝[≠] 0) (𝓝 (s⁻¹ • a))) ∧
      (RegularTime x t₀ ↔ a = 0) := by
  obtain ⟨M, hM⟩ := hM
  set g : ℂ → V := fun t => (t - t₀) • x t with hg
  have hne : ∀ᶠ t in 𝓝[≠] t₀, t ≠ t₀ := eventually_mem_nhdsWithin
  have hgM : ∀ᶠ t in 𝓝[≠] t₀, ‖g t‖ ≤ M := by
    filter_upwards [hM, hne] with t h1 h2
    have h3 : 0 < ‖t - t₀‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
    rw [hg]; simp only [norm_smul]
    rw [le_div_iff₀ h3] at h1
    linarith
  have hgd : ∀ᶠ t in 𝓝[≠] t₀, HasDerivAt g ((t - t₀) • (B (x t) (x t) + L (x t) + c) + (1 : ℂ) • x t) t := by
    filter_upwards [hx] with t h1
    exact ((hasDerivAt_id t).sub_const t₀).smul h1
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ 𝓝 t₀, ∀ t ∈ s, t ≠ t₀ → DifferentiableAt ℂ g t ∧ ‖g t‖ ≤ M := by
    have := (hgd.and hgM)
    rw [eventually_nhdsWithin_iff] at this
    exact ⟨_, this, fun t ht h => ⟨(ht h).1.differentiableAt, (ht h).2⟩⟩
  set a : V := limUnder (𝓝[≠] t₀) g with ha
  set G : ℂ → V := Function.update g t₀ a with hG
  have hGd : DifferentiableOn ℂ G s := by
    refine Complex.differentiableOn_update_limUnder_of_bddAbove hs
      (fun t ht => (hs' t ht.1 ht.2).1.differentiableWithinAt) ⟨M, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (hs' t ht.1 ht.2).2
  have hGa : AnalyticAt ℂ G t₀ := hGd.analyticAt hs
  have hG0 : G t₀ = a := by simp [hG]
  have hGg : ∀ t, t ≠ t₀ → G t = g t := fun t ht => by simp [hG, ht]
  have hGt : Tendsto G (𝓝[≠] t₀) (𝓝 a) := by
    have := hGa.continuousAt.tendsto
    rw [hG0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hgt : Tendsto g (𝓝[≠] t₀) (𝓝 a) :=
    hGt.congr' (by filter_upwards [hne] with t ht using hGg t ht)
  have hsub : Tendsto (fun t : ℂ => t - t₀) (𝓝[≠] t₀) (𝓝 0) := by
    have : Tendsto (fun t : ℂ => t - t₀) (𝓝 t₀) (𝓝 (t₀ - t₀)) := (continuous_sub_right t₀).tendsto t₀
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have key : a + B a a = 0 := by
    have h1 : Tendsto (fun t => (t - t₀) • deriv G t) (𝓝[≠] t₀) (𝓝 ((0 : ℂ) • deriv G t₀)) :=
      hsub.smul (hGa.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have h2 : Tendsto (fun t => g t + B (g t) (g t) + (t - t₀) • L (g t) + (t - t₀) • (t - t₀) • c) (𝓝[≠] t₀)
        (𝓝 (a + B a a + (0 : ℂ) • L a + (0 : ℂ) • (0 : ℂ) • c)) := by
      have hB : Tendsto (fun t => B (g t) (g t)) (𝓝[≠] t₀) (𝓝 (B a a)) :=
        ((B.continuous.clm_apply continuous_id).tendsto a).comp hgt
      exact ((hgt.add hB).add (hsub.smul ((L.continuous.tendsto a).comp hgt))).add
        (hsub.smul (hsub.smul tendsto_const_nhds))
    have h3 : (fun t => (t - t₀) • deriv G t) =ᶠ[𝓝[≠] t₀]
        fun t => g t + B (g t) (g t) + (t - t₀) • L (g t) + (t - t₀) • (t - t₀) • c := by
      filter_upwards [hgd, hne] with t h4 h5
      have h6 : G =ᶠ[𝓝 t] g := by
        filter_upwards [isOpen_ne.mem_nhds h5] with u hu using hGg u hu
      rw [h6.deriv_eq, h4.deriv]
      simp only [hg, map_smul, ContinuousLinearMap.smul_apply, smul_add, one_smul]
      abel
    have h7 := tendsto_nhds_unique (h1.congr' h3) h2
    simpa using h7.symm
  refine ⟨a, key, ?_, ?_⟩
  · intro s hs0
    have h1 : Tendsto (fun lam : ℂ => t₀ + lam * s) (𝓝[≠] 0) (𝓝[≠] t₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun lam : ℂ => t₀ + lam * s) (𝓝 0) (𝓝 (t₀ + 0 * s)) :=
          (Continuous.tendsto (by fun_prop) 0)
        rw [zero_mul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [eventually_mem_nhdsWithin] with lam hl
        have hl' : lam ≠ 0 := hl
        simp [hl', hs0]
    refine ((hgt.comp h1).const_smul s⁻¹).congr fun lam => ?_
    simp only [Function.comp, hg, rescale, add_sub_cancel_left, smul_smul]
    congr 1
    field_simp
  · constructor
    · rintro ⟨y, hy, hxy⟩
      have h1 : Tendsto (fun t => (t - t₀) • y t) (𝓝[≠] t₀) (𝓝 ((0 : ℂ) • y t₀)) :=
        hsub.smul (hy.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      rw [zero_smul] at h1
      refine tendsto_nhds_unique hgt (h1.congr' ?_)
      filter_upwards [hxy] with t ht
      simp only [hg, ht]
    · intro h0
      refine ⟨dslope G t₀, ?_, ?_⟩
      · exact ((Complex.differentiableOn_dslope hs).2 hGd).analyticAt hs
      · filter_upwards [hne] with t ht
        rw [dslope_of_ne _ ht, slope_def_module, hG0, h0, sub_zero, hGg t ht, hg]
        simp only
        rw [inv_smul_smul₀ (sub_ne_zero.2 ht)]

theorem lin (B : V →L[ℂ] V →L[ℂ] V) (a : V) (v : V) (n : ℤ) :
    ((∀ s : ℂ, s ≠ 0 → HasDerivAt (fun s : ℂ => s ^ (n - 1) • v)
          (B (s⁻¹ • a) (s ^ (n - 1) • v) + B (s ^ (n - 1) • v) (s⁻¹ • a)) s) ↔ B a v + B v a = ((n : ℂ) - 1) • v) ∧
        ∀ lam s : ℂ, lam ≠ 0 → s ≠ 0 →
          rescale lam 0 (fun s : ℂ => s ^ (n - 1) • v) s = lam ^ n • (s ^ (n - 1) • v) := by
  have hd : ∀ s : ℂ, s ≠ 0 → HasDerivAt (fun s : ℂ => s ^ (n - 1) • v)
      ((((n - 1 : ℤ) : ℂ) * s ^ (n - 1 - 1)) • v) s := fun s hs =>
    (hasDerivAt_zpow (n - 1) s (Or.inl hs)).smul_const v
  refine ⟨⟨fun h => ?_, fun h s hs => ?_⟩, fun lam s hl hs => ?_⟩
  · have := (h 1 one_ne_zero).unique (hd 1 one_ne_zero)
    simpa using this
  · refine (hd s hs).congr_deriv ?_
    have e : B (s⁻¹ • a) (s ^ (n - 1) • v) + B (s ^ (n - 1) • v) (s⁻¹ • a)
        = (s⁻¹ * s ^ (n - 1)) • (B a v + B v a) := by
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul, smul_add]
      rw [mul_comm (s ^ (n - 1)) s⁻¹]
    rw [e, h, smul_smul, zpow_sub_one₀ hs (n - 1)]
    congr 1
    push_cast
    ring
  · simp only [rescale, zero_add, mul_zpow, smul_smul]
    congr 1
    rw [zpow_sub_one₀ hl]
    field_simp

end

noncomputable def pr1 : ℂ × ℂ →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ
noncomputable def pr2 : ℂ × ℂ →L[ℂ] ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ

/-- `(p, q) ↦ f p * g q • v` -/
noncomputable def tens (f g : ℂ × ℂ →L[ℂ] ℂ) (v : ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  f.smulRight (g.smulRight v)

theorem tens_apply (f g : ℂ × ℂ →L[ℂ] ℂ) (v p q : ℂ × ℂ) : tens f g v p q = (f p * g q) • v := by
  simp [tens, smul_smul]

theorem hInv (b t : ℂ) (h : t ≠ b) : HasDerivAt (fun t : ℂ => (t - b)⁻¹) (-((t - b)⁻¹ * (t - b)⁻¹)) t := by
  have := ((hasDerivAt_id t).sub_const b).inv (sub_ne_zero.2 h)
  refine this.congr_deriv ?_
  simp only [id]
  rw [neg_div, one_div, pow_two, mul_inv]

theorem two : ∃ (B : ℂ × ℂ →L[ℂ] ℂ × ℂ →L[ℂ] ℂ × ℂ) (x : ℂ → ℂ × ℂ) (t₁ t₂ : ℂ) (a₁ a₂ : ℂ × ℂ),
      (∀ t, t ≠ t₁ → t ≠ t₂ → SolvesAt B 0 0 x t) ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₁ ≠ a₂ ∧
      (∀ s, s ≠ 0 → Tendsto (fun lam => rescale lam t₁ x s) (𝓝[≠] 0) (𝓝 (s⁻¹ • a₁))) ∧
      (∀ s, s ≠ 0 → Tendsto (fun lam => rescale lam t₂ x s) (𝓝[≠] 0) (𝓝 (s⁻¹ • a₂))) := by
  have aux : ∀ d s : ℂ, d ≠ 0 → Tendsto (fun lam : ℂ => lam * (d + lam * s)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    intro d s hd
    have : ContinuousAt (fun lam : ℂ => lam * (d + lam * s)⁻¹) 0 := by
      refine continuousAt_id.mul (ContinuousAt.inv₀ (by fun_prop) (by simpa using hd))
    have h := this.tendsto
    simp only [zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have aux2 : ∀ s : ℂ, s ≠ 0 → Tendsto (fun lam : ℂ => lam * (lam * s)⁻¹) (𝓝[≠] 0) (𝓝 s⁻¹) := by
    intro s hs
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with lam hl
    have hl' : lam ≠ 0 := hl
    field_simp
  refine ⟨tens pr1 pr1 (-1, 0) + tens pr2 pr2 (0, -1), fun t => ((t - 0)⁻¹, (t - 1)⁻¹), 0, 1, (1, 0), (0, 1), ?_,
    by simp, by simp, by simp, ?_, ?_⟩
  · intro t h0 h1
    unfold SolvesAt
    refine ((hInv 0 t h0).prodMk (hInv 1 t h1)).congr_deriv ?_
    simp [tens_apply, pr1, pr2]
  · intro s hs
    have h := (aux2 s hs).prodMk_nhds (aux (-1) s (by simp))
    refine (h.congr fun lam => ?_).trans_eq ?_
    · simp [rescale, sub_eq_add_neg, add_comm]
    · simp
  · intro s hs
    have h := (aux 1 s one_ne_zero).prodMk_nhds (aux2 s hs)
    refine (h.congr fun lam => ?_).trans_eq ?_
    · simp [rescale]
    · simp

theorem bad : ∃ (B : ℂ × ℂ →L[ℂ] ℂ × ℂ →L[ℂ] ℂ × ℂ) (x : ℂ → ℂ × ℂ),
      (∀ t, t ≠ 0 → SolvesAt B 0 0 x t) ∧
      ∀ s, s ≠ 0 → ¬ ∃ b, Tendsto (fun lam => rescale lam 0 x s) (𝓝[≠] 0) (𝓝 b) := by
  refine ⟨tens pr1 pr1 (-1, 0) + tens pr1 pr2 (0, -3), fun t => (t⁻¹, t ^ (-3 : ℤ)), ?_, ?_⟩
  · intro t ht
    unfold SolvesAt
    refine ((hasDerivAt_inv ht).prodMk (hasDerivAt_zpow (-3) t (Or.inl ht))).congr_deriv ?_
    have e : t ^ (-3 - 1 : ℤ) = t⁻¹ * t ^ (-3 : ℤ) := by
      rw [zpow_sub_one₀ ht]; ring
    rw [e]
    ext
    · simp [tens_apply, pr1, pr2]; ring
    · simp [tens_apply, pr1, pr2]; ring
  · rintro s hs ⟨b, hb⟩
    have h1 : Tendsto (fun lam => (rescale lam 0 (fun t : ℂ => (t⁻¹, t ^ (-3 : ℤ))) s).2) (𝓝[≠] 0) (𝓝 b.2) :=
      (continuous_snd.tendsto b).comp hb
    have h2 : Tendsto (fun lam : ℂ => lam ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun lam : ℂ => lam ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 := h2.mul h1
    rw [zero_mul] at h3
    have h4 : Tendsto (fun _ : ℂ => s ^ (-3 : ℤ)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      refine h3.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with lam hl
      have hl' : lam ≠ 0 := hl
      simp only [rescale, zero_add, Prod.smul_snd, smul_eq_mul, mul_zpow]
      have e : lam ^ 2 * (lam * (lam ^ (-3 : ℤ) * s ^ (-3 : ℤ))) = (lam ^ 3 * lam ^ (-3 : ℤ)) * s ^ (-3 : ℤ) := by ring
      rw [e, zpow_neg, show (lam ^ (3 : ℤ)) = lam ^ 3 from by norm_cast, mul_inv_cancel₀ (pow_ne_zero 3 hl'), one_mul]
    exact zpow_ne_zero (-3) hs (tendsto_nhds_unique tendsto_const_nhds h4)

end OMA.P134939

open OMA.P134939 in
theorem OMA.solution : type_of% @OMA.S_mo_134939.main := by
  refine ⟨?_, two, bad⟩
  intro V _ _ _ B L c
  exact ⟨flow B L c, fixed B, limit B L c, fun a _ v n => lin B a v n⟩
