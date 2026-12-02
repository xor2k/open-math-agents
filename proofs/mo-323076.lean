import OMAStatements.S_mo_323076

open Filter Set OMA.S_mo_323076
open scoped Topology

private lemma cost_pos {c₀ c₁ u : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁)
    (hu : u ∈ Icc 0 1) : 0 < cost c₀ c₁ u := by
  rcases hu.1.eq_or_lt with rfl | hu_pos
  · simpa [cost] using h₀
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) h₀.le) (mul_pos hu_pos h₁)

private lemma one_sub_recontrol {c₀ c₁ u : ℝ} (hc : cost c₀ c₁ u ≠ 0) :
    1 - recontrol c₀ c₁ u = (1 - u) * c₀ / cost c₀ c₁ u := by
  unfold recontrol
  field_simp [hc]
  unfold cost
  ring

private lemma recontrol_properties (c₀ c₁ : ℝ) (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    StrictMonoOn (recontrol c₀ c₁) (Icc 0 1) ∧
    recontrol c₀ c₁ 0 = 0 ∧ recontrol c₀ c₁ 1 = 1 ∧
    ∀ u ∈ Icc 0 1, 0 < cost c₀ c₁ u ∧ recontrol c₀ c₁ u ∈ Icc 0 1 ∧
      recontrol c₁ c₀ (recontrol c₀ c₁ u) = u := by
  have hmono : StrictMonoOn (recontrol c₀ c₁) (Icc 0 1) := by
    intro u hu v hv huv
    unfold recontrol
    apply (div_lt_div_iff₀ (cost_pos h₀ h₁ hu) (cost_pos h₀ h₁ hv)).2
    have h := mul_pos (mul_pos h₀ h₁) (sub_pos.mpr huv)
    unfold cost
    nlinarith only [h]
  have hr₀ : recontrol c₀ c₁ 0 = 0 := by simp [recontrol]
  have hr₁ : recontrol c₀ c₁ 1 = 1 := by simp [recontrol, cost, h₁.ne']
  refine ⟨hmono, hr₀, hr₁, ?_⟩
  intro u hu
  have hc := cost_pos h₀ h₁ hu
  refine ⟨hc, ⟨?_, ?_⟩, ?_⟩
  · rw [← hr₀]
    exact hmono.monotoneOn (by simp) hu hu.1
  · rw [← hr₁]
    exact hmono.monotoneOn hu (by simp) hu.2
  · have hswap : cost c₁ c₀ (recontrol c₀ c₁ u) = c₀ * c₁ / cost c₀ c₁ u := by
      rw [cost, one_sub_recontrol hc.ne']
      unfold recontrol
      field_simp [hc.ne']
      ring
    rw [recontrol, hswap]
    unfold recontrol
    field_simp [hc.ne', h₀.ne', h₁.ne']

private lemma scaled_blend {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F₀ F₁ : E) (c₀ c₁ u : ℝ) (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hu : u ∈ Icc 0 1) :
    (cost c₀ c₁ u)⁻¹ • blend F₀ F₁ u =
      blend (c₀⁻¹ • F₀) (c₁⁻¹ • F₁) (recontrol c₀ c₁ u) := by
  have hc := (cost_pos h₀ h₁ hu).ne'
  have hleft : (cost c₀ c₁ u)⁻¹ * (1 - u) = (1 - recontrol c₀ c₁ u) * c₀⁻¹ := by
    rw [one_sub_recontrol hc]
    field_simp [hc, h₀.ne']
  have hright : (cost c₀ c₁ u)⁻¹ * u = recontrol c₀ c₁ u * c₁⁻¹ := by
    unfold recontrol
    field_simp [hc, h₁.ne']
  simp only [blend, smul_add, smul_smul, hleft, hright]

private lemma pairing_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℝ → E) (p : ℝ → E →L[ℝ] ℝ) (F₀ F₁ G : E → E)
    (D₀ D₁ DG : E →L[ℝ] E) (p' : E →L[ℝ] ℝ) (u t : ℝ)
    (hx : HasDerivAt x (F₀ (x t) + u • F₁ (x t)) t)
    (hp : HasDerivAt p p' t) (hG : HasFDerivAt G DG (x t))
    (hadjoint : ∀ h, p' h = -(p t (D₀ h + u • D₁ h))) :
    HasDerivAt (fun s => p s (G (x s)))
      (p t (bracket D₀ DG (F₀ (x t)) (G (x t)) +
        u • bracket D₁ DG (F₁ (x t)) (G (x t)))) t := by
  have hvalue :
      p t (bracket D₀ DG (F₀ (x t)) (G (x t)) +
        u • bracket D₁ DG (F₁ (x t)) (G (x t))) =
      p' (G (x t)) + p t (DG (F₀ (x t) + u • F₁ (x t))) := by
    simp only [bracket, hadjoint, map_add, map_smul, map_sub, smul_eq_mul]
    ring
  rw [hvalue]
  exact hp.clm_apply (hG.comp_hasDerivAt t hx)

private lemma switching_zero_unique (a b : ℝ) (Φ A B : ℝ → ℝ)
    (hcont : ContinuousOn Φ (Icc a b))
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ Φ t)
    (hode : ∀ t ∈ Ioo a b, 0 < A t ∧
      deriv (deriv Φ) t = A t * Φ t + B t * deriv Φ t)
    (hsimple : ∀ t ∈ Ioo a b, Φ t = 0 → deriv Φ t ≠ 0) :
    ∀ s t, s ∈ Icc a b → t ∈ Icc a b → Φ s = 0 → Φ t = 0 → s = t := by
  suffices ordered : ∀ {s t : ℝ}, s ∈ Icc a b → t ∈ Icc a b →
      Φ s = 0 → Φ t = 0 → s < t → False by
    intro s t hs ht hzs hzt
    rcases lt_trichotomy s t with hst | hst | hts
    · exact (ordered hs ht hzs hzt hst).elim
    · exact hst
    · exact (ordered ht hs hzt hzs hts).elim
  intro s t hs ht hzs hzt hst
  obtain ⟨c, hc, hext⟩ := exists_Ioo_extr_on_Icc hst
    (hcont.mono (Icc_subset_Icc hs.1 ht.2)) (hzs.trans hzt.symm)
  have hc' : c ∈ Ioo a b := ⟨hs.1.trans_lt hc.1, hc.2.trans_le ht.2⟩
  have hn := Icc_mem_nhds hc.1 hc.2
  have hd : deriv Φ c = 0 := (hext.isLocalExtr hn).deriv_eq_zero
  have hnonzero : Φ c ≠ 0 := fun h => hsimple c hc' h hd
  obtain ⟨hA, hdd⟩ := hode c hc'
  rw [hd, mul_zero, add_zero] at hdd
  have hca := (hdiff c hc').continuousAt
  -- The equation forces the opposite local extremum at a nonzero extremal value.
  have hboth : IsLocalMin Φ c ∧ IsLocalMax Φ c := by
    rcases hext with hmin | hmax
    · have hnonpos : Φ c ≤ 0 := (hmin (left_mem_Icc.mpr hst.le)).trans_eq hzs
      have hneg : deriv (deriv Φ) c < 0 := hdd.trans_lt
        (mul_neg_of_pos_of_neg hA (lt_of_le_of_ne hnonpos hnonzero))
      exact ⟨IsMinOn.isLocalMin hmin hn, isLocalMax_of_deriv_deriv_neg hneg hd hca⟩
    · have hnonneg : 0 ≤ Φ c := hzs ▸ hmax (left_mem_Icc.mpr hst.le)
      have hpos : 0 < deriv (deriv Φ) c := hdd.symm ▸
        mul_pos hA (lt_of_le_of_ne hnonneg hnonzero.symm)
      exact ⟨isLocalMin_of_deriv_deriv_pos hpos hd hca, IsMaxOn.isLocalMax hmax hn⟩
  have hconstant : Φ =ᶠ[𝓝 c] (fun _ => Φ c) := by
    filter_upwards [hboth.1, hboth.2] with z hmin hmax
    exact le_antisymm hmax hmin
  have hd0 : deriv (deriv Φ) c = 0 := by
    simpa using hconstant.deriv.deriv_eq
  exact (mul_ne_zero hA.ne' hnonzero) (hdd.symm.trans hd0)

theorem OMA.solution : type_of% @OMA.S_mo_323076.main := by
  refine ⟨recontrol_properties, scaled_blend, ?_, ?_, pairing_deriv, switching_zero_unique, ?_, ?_⟩
  · intro E _ _ x τ t s d c₀ c₁ u F₀ F₁ hc₀ hc₁ hu hinv ht hτ hx
    have hleft : τ ∘ t = id := funext hinv
    have hchain := hτ.comp s ht
    rw [hleft] at hchain
    have hd : d = (cost c₀ c₁ u)⁻¹ := eq_inv_of_mul_eq_one_right (hchain.unique (hasDerivAt_id s))
    rw [← scaled_blend F₀ F₁ c₀ c₁ u hc₀ hc₁ hu, ← hd]
    exact hx.scomp s ht
  · intro E _ _ F₀ F₁ L₀ L₁ z D₀ D₁ dL₀ dL₁ hF₀ hF₁ hL₀ hL₁
    exact ⟨(hF₀.prodMk hL₀).comp z hasFDerivAt_fst, (hF₁.prodMk hL₁).comp z hasFDerivAt_fst, rfl⟩
  · intro E _ _ a b x p F₀ F₁ G D₀ D₁ DG dp u A B hcont hdata hG hclose hsimple
    let Φ := fun t => p t (F₁ (x t))
    let Ψ := fun t => p t (G (x t))
    have hΦ (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt Φ (Ψ t) t := by
      obtain ⟨hx, hp, hF₁, -, hadjoint⟩ := hdata t ht
      have h := pairing_deriv x p F₀ F₁ F₁ (D₀ t) (D₁ t) (D₁ t) (dp t) (u t) t
        hx hp hF₁ hadjoint
      change HasDerivAt Φ (p t (G (x t))) t
      rw [hG t ht]
      simpa [bracket] using h
    have hΨ (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt Ψ (A t * Φ t + B t * Ψ t) t := by
      obtain ⟨hx, hp, -, hDG, hadjoint⟩ := hdata t ht
      have h := pairing_deriv x p F₀ F₁ G (D₀ t) (D₁ t) (DG t) (dp t) (u t) t
        hx hp hDG hadjoint
      rw [(hclose t ht).2] at h
      simpa only [Φ, Ψ, map_add, map_smul, smul_eq_mul] using h
    have hderiv : EqOn (deriv Φ) Ψ (Ioo a b) := fun t ht => (hΦ t ht).deriv
    refine switching_zero_unique a b Φ A B hcont (fun t ht => (hΦ t ht).differentiableAt) ?_ ?_
    · intro t ht
      have heq : deriv Φ =ᶠ[𝓝 t] Ψ := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
        exact hderiv hz
      refine ⟨(hclose t ht).1, ?_⟩
      rw [heq.deriv_eq, (hΨ t ht).deriv, hderiv ht]
    · intro t ht hz
      rw [hderiv ht]
      exact hsimple t ht hz
  · intro H Φ u hu hmax
    constructor
    · intro hpos
      by_contra hne
      have hu' := lt_of_le_of_ne hu.2 hne
      nlinarith only [hmax 1 (by simp), mul_pos hpos (sub_pos.mpr hu')]
    · intro hneg
      by_contra hne
      have hu' := lt_of_le_of_ne hu.1 (Ne.symm hne)
      nlinarith only [hmax 0 (by simp), mul_neg_of_neg_of_pos hneg hu']
