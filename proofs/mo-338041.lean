import OMAStatements.S_mo_338041
open OMA.S_mo_338041 Set Filter Topology
open scoped RealInnerProductSpace

namespace OMA_Helpers

lemma second_nonpos {g : ℝ → ℝ} (hm : IsLocalMax g 0) (hc : ContinuousAt g 0) :
    deriv (deriv g) 0 ≤ 0 := by
  by_contra! h
  have hn := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have he : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hm, hn] with t ht hu using le_antisymm ht hu
  have hz := he.deriv.deriv.self_of_nhds
  simp at hz
  linarith

lemma curve {f : ℝ → Space} (hf : ContDiffAt ℝ 2 f 0)
    (hm : IsLocalMax (fun t => ⟪f t, f t⟫) 0) (hu : ‖deriv f 0‖ = 1) :
    ⟪f 0, deriv f 0⟫ = 0 ∧ ⟪f 0, deriv (deriv f) 0⟫ ≤ -1 := by
  have hd := (hf.differentiableAt (by norm_num)).hasDerivAt
  have h2 : ContDiffAt ℝ 1 (deriv f) 0 := hf.derivWithin (by norm_num)
  have he := (h2.differentiableAt one_ne_zero).hasDerivAt
  have hg := hd.inner ℝ hd
  have hz := hm.hasDerivAt_eq_zero hg
  rw [real_inner_comm (f 0)] at hz
  refine ⟨by linarith, ?_⟩
  have eq : deriv (fun t => ⟪f t, f t⟫) =ᶠ[𝓝 0]
      (fun t => ⟪f t, deriv f t⟫) + (fun t => ⟪deriv f t, f t⟫) := by
    filter_upwards [hf.eventually (by norm_num)] with t ht
    have d := (ht.differentiableAt (by norm_num)).hasDerivAt
    exact (d.inner ℝ d).deriv
  have h := second_nonpos hm hg.continuousAt
  rw [eq.deriv.self_of_nhds, ((hd.inner ℝ he).add (he.inner ℝ hd)).deriv,
    real_inner_comm (f 0), real_inner_self_eq_norm_sq, hu] at h
  linarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_338041.main := by
  rintro ⟨s, hs, hc, h⟩
  obtain ⟨p, hp, hm⟩ := hc.exists_isMaxOn hs
    (show ContinuousOn (fun x : Space => ⟪x, x⟫) s from
      (continuous_id.inner continuous_id).continuousOn)
  obtain ⟨U, V, X, ho, h0, _, _, hx, _, hi, hd, _, hu, hv, _, a, b, hab⟩ := h p hp
  have step (c : ℝ → ℝ × ℝ) (cz : c 0 = (0, 0)) (dc : ContDiff ℝ 2 c)
      (hn : ‖deriv (X ∘ c) 0‖ = 1) :
      ⟪p, deriv (X ∘ c) 0⟫ = 0 ∧ ⟪p, deriv (deriv (X ∘ c)) 0⟫ ≤ -1 := by
    have hU : U ∈ 𝓝 (c 0) := ho.mem_nhds (cz.symm ▸ h0)
    have d := (hd.contDiffAt hU).comp (0 : ℝ) dc.contDiffAt
    have m : IsLocalMax (fun t => ⟪X (c t), X (c t)⟫) 0 := by
      filter_upwards [dc.continuous.continuousAt hU] with t ht
      simp only [cz, hx]
      have hmem : X (c t) ∈ s ∩ V := hi ▸ mem_image_of_mem X ht
      exact hm hmem.1
    simpa only [Function.comp_apply, cz, hx] using OMA_Helpers.curve d m hn
  obtain ⟨hu0, hu2⟩ := step (fun t => (t, 0)) rfl (by fun_prop) hu
  obtain ⟨hv0, hv2⟩ := step (fun t => (0, t)) rfl (by fun_prop) hv
  have e := congrArg (fun x => ⟪p, x⟫) hab
  simp only [inner_add_right, real_inner_smul_right] at e
  unfold firstCurve secondCurve at e
  simp only [Function.comp_def] at hu0 hv0 hu2 hv2
  rw [hu0, hv0] at e
  linarith
