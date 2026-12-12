import OMAStatements.S_mo_478077

open Filter Topology
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_478077.main := by
  intro J _ p q c hq hpq hqx hcp hana hb x
  let f : ℂ × ℂ → ℂ × ℂ := c x ∘ q
  have hf_ana : AnalyticAt ℂ f x := hana x
  have hf_deriv : HasFDerivAt f (fderiv ℂ f x) x := hf_ana.differentiableAt.hasFDerivAt
  have hsrc : ∀ᶠ w in 𝓝 x, q w ∈ (c x).source :=
    hq.continuousAt.eventually_mem ((c x).open_source.mem_nhds (hqx x))
  have hfst : ∀ᶠ w in 𝓝 x, (f w).1 = w.1 :=
    hsrc.mono fun w hw => by simp [f, hcp x (q w) hw, hpq w]
  have hf1 : HasFDerivAt (fun w => (f w).1) (ContinuousLinearMap.fst ℂ ℂ ℂ) x :=
    hasFDerivAt_fst.congr_of_eventuallyEq hfst
  have hf1' : HasFDerivAt (fun w => (f w).1) ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ f x)) x :=
    hasFDerivAt_fst.comp x hf_deriv
  have hD1 : ∀ u : ℂ × ℂ, (fderiv ℂ f x u).1 = u.1 := by
    intro u
    simpa using congr_arg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L u) (hf1'.unique hf1)
  let γ : ℂ → ℂ × ℂ := fun z => (x.1, z)
  have hγ : HasDerivAt γ ((0:ℂ), (1:ℂ)) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  have hφ : HasDerivAt (fun z => (f (x.1, z)).2) (fderiv ℂ f x (0, 1)).2 x.2 := by
    have h2 : HasFDerivAt (fun w => (f w).2) ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ f x)) x :=
      hasFDerivAt_snd.comp x hf_deriv
    exact h2.comp_hasDerivAt x.2 hγ
  obtain ⟨b, hb_ana, hb_eq⟩ := hb x
  have hb_deriv : HasDerivAt b (deriv b (f x).2) (f x).2 := hb_ana.differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun z => b (f (x.1, z)).2) (deriv b (f x).2 * (fderiv ℂ f x (0, 1)).2) x.2 :=
    hb_deriv.comp x.2 hφ
  have hid : HasDerivAt (fun z => b (f (x.1, z)).2) 1 x.2 :=
    (hasDerivAt_id x.2).congr_of_eventuallyEq hb_eq
  have hβ_ne : (fderiv ℂ f x (0, 1)).2 ≠ 0 :=
    right_ne_zero_of_mul_eq_one (hcomp.unique hid)
  let α : ℂ := (fderiv ℂ f x (1, 0)).2
  let β : ℂ := (fderiv ℂ f x (0, 1)).2
  have hββ : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ_ne
  have hD_apply : ∀ u : ℂ × ℂ, fderiv ℂ f x u = (u.1, u.1 * α + u.2 * β) := by
    intro u
    have hu : u.1 • ((1:ℂ), (0:ℂ)) + u.2 • ((0:ℂ), (1:ℂ)) = u := by ext <;> simp
    have hD2 : (fderiv ℂ f x u).2 = u.1 * α + u.2 * β := by
      calc (fderiv ℂ f x u).2 = (fderiv ℂ f x (u.1 • ((1:ℂ), (0:ℂ)) + u.2 • ((0:ℂ), (1:ℂ)))).2 := by
              rw [hu]
        _ = u.1 * α + u.2 * β := by
              rw [map_add, map_smul, map_smul]
              simp [α, β, smul_eq_mul]
    exact Prod.ext (hD1 u) hD2
  let D_inv : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.fst ℂ ℂ ℂ)
      (β⁻¹ • (ContinuousLinearMap.snd ℂ ℂ ℂ - α • ContinuousLinearMap.fst ℂ ℂ ℂ))
  have h_left : ∀ u : ℂ × ℂ, D_inv (fderiv ℂ f x u) = u := by
    intro u
    rw [hD_apply u]
    ext
    · simp [D_inv]
    · simp only [D_inv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]
      linear_combination u.2 * hββ
  have h_right : ∀ v : ℂ × ℂ, fderiv ℂ f x (D_inv v) = v := by
    intro v
    rw [hD_apply]
    ext
    · simp [D_inv]
    · simp only [D_inv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]
      linear_combination (v.2 - v.1 * α) * hββ
  let e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
    ContinuousLinearEquiv.equivOfInverse (fderiv ℂ f x) D_inv h_left h_right
  have he_deriv : HasFDerivAt f (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) x := hf_deriv
  refine ⟨e.bijective, ?_⟩
  have hc : ContDiffAt ℂ ω f x := hf_ana.contDiffAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let r := hc.localInverse he_deriv hn
  have hr_ana : AnalyticAt ℂ r (f x) := (hc.to_localInverse he_deriv hn).analyticAt
  have hr_left : ∀ᶠ w in 𝓝 x, r (f w) = w :=
    (hc.hasStrictFDerivAt' he_deriv hn).eventually_left_inverse
  have hr_right : ∀ᶠ y in 𝓝 (f x), f (r y) = y :=
    (hc.hasStrictFDerivAt' he_deriv hn).eventually_right_inverse
  refine ⟨r ∘ c x, ?_, hr_left, ?_⟩
  · have htgt : (c x).target ∈ 𝓝 (f x) :=
      (c x).open_target.mem_nhds ((c x).map_source (hqx x))
    have hcongr : r =ᶠ[𝓝 (f x)] ((r ∘ c x) ∘ (c x).symm) :=
      Filter.eventually_of_mem htgt fun u hu => by simp [(c x).right_inv hu]
    exact hr_ana.congr hcongr
  · have hcs : ContinuousAt (c x) (q x) := (c x).continuousAt (hqx x)
    have hr_cont : ContinuousAt r (c x (q x)) := hr_ana.continuousAt
    have hg_cont : ContinuousAt (r ∘ c x) (q x) := ContinuousAt.comp hr_cont hcs
    have h1 : ∀ᶠ y in 𝓝 (q x), y ∈ (c x).source :=
      (c x).open_source.mem_nhds (hqx x)
    have h2 : ∀ᶠ y in 𝓝 (q x), q (r (c x y)) ∈ (c x).source :=
      (hq.continuousAt.comp hg_cont).eventually_mem
        (by
          have : r (c x (q x)) = x := hc.localInverse_apply_image he_deriv hn
          simpa [Function.comp_apply, this] using (c x).open_source.mem_nhds (hqx x))
    have h3 : ∀ᶠ y in 𝓝 (q x), f (r (c x y)) = c x y := hcs.eventually hr_right
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    exact (c x).injOn hy2 hy1 hy3
