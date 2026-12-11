import OMAStatements.S_mo_374289

namespace OMA.Helper
open Complex OMA.S_mo_374289

noncomputable def G {n : ℕ} (L : E n →L[ℝ] ℝ) : E n →ₗ[ℂ] ℂ where
  toFun v := (((L v : ℝ) : ℂ) - I * ((L (I • v) : ℝ) : ℂ)) / 2
  map_add' u v := by simp [smul_add]; ring
  map_smul' c v := by
    have key : ∀ (a : ℝ) (w : E n), L ((a : ℂ) • w) = a * L w := by
      intro a w; rw [Complex.coe_smul, L.map_smul, smul_eq_mul]
    have hc : ∀ w : E n, c • w = (c.re : ℂ) • w + (c.im : ℂ) • (I • w) := by
      intro w
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, mul_smul]
    have h1 : L (c • v) = c.re * L v + c.im * L (I • v) := by
      rw [hc, L.map_add, key, key]
    have h2 : L (I • (c • v)) = c.re * L (I • v) - c.im * L v := by
      rw [smul_comm, hc, L.map_add, key, key, smul_smul, I_mul_I, neg_one_smul, L.map_neg]; ring
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [h1, h2]
    apply Complex.ext <;> simp <;> ring

end OMA.Helper

open OMA.S_mo_374289 in
theorem OMA.solution : type_of% @OMA.S_mo_374289.main := by
  intro n hn D hDo hDc _ hC K hKD hK
  apply Metric.isCompact_of_isClosed_isBounded
  · apply isClosed_of_closure_subset
    intro z hz
    by_cases hzD : z ∈ D
    · refine ⟨hzD, fun f hf M hM => ?_⟩
      by_contra hlt
      push_neg at hlt
      have hcont : ContinuousAt f z := (hf.differentiableAt (hDo.mem_nhds hzD)).continuousAt
      have h1 : {y | M < ‖f y‖} ∈ nhds z := (hcont.norm).preimage_mem_nhds (isOpen_Ioi.mem_nhds hlt)
      obtain ⟨y, hy, hyh⟩ := mem_closure_iff_nhds.1 hz _ (Filter.inter_mem h1 (hDo.mem_nhds hzD))
      exact absurd (hyh.2 f hf M hM) (not_le.2 hy.1)
    · exfalso
      obtain ⟨r, hr⟩ := ‹∃ r, Defines D r›
      have hzcl : z ∈ closure D := closure_mono (fun y hy => hy.1) hz
      have hzf : z ∈ frontier D := by
        rw [frontier, hDo.interior_eq]; exact ⟨hzcl, hzD⟩
      obtain ⟨C, hCpos, hCb⟩ := hC r hr
      set L := fderiv ℝ r z
      have hdel : ∀ y, delta r z y = OMA.Helper.G L (y - z) := fun y => rfl
      have hGc : Continuous (OMA.Helper.G L) := LinearMap.continuous_of_finiteDimensional _
      obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, Metric.ball z ε ⊆ Kᶜ :=
        Metric.isOpen_iff.1 hK.isClosed.isOpen_compl z (fun h => hzD (hKD h))
      have hlow : ∀ y ∈ D, C * ‖y - z‖ ^ 2 ≤ ‖OMA.Helper.G L (y - z)‖ := by
        intro y hy
        have := hCb z hzf y (subset_closure hy)
        rwa [hdel] at this
      have hpos : ∀ y ∈ D, 0 < ‖OMA.Helper.G L (y - z)‖ := by
        intro y hy
        have h3 : y - z ≠ 0 := sub_ne_zero.2 (fun h => hzD (h ▸ hy))
        have h4 : 0 < ‖y - z‖ := norm_pos_iff.2 h3
        exact lt_of_lt_of_le (by positivity) (hlow y hy)
      have hf : DifferentiableOn ℂ (fun y => (OMA.Helper.G L (y - z))⁻¹) D := by
        have hd : Differentiable ℂ (fun y => OMA.Helper.G L (y - z)) := by
          have := (OMA.Helper.G L).toContinuousLinearMap.differentiable.comp
            (differentiable_id.sub_const z)
          exact this
        exact hd.differentiableOn.inv (fun y hy => norm_pos_iff.1 (hpos y hy))
      have hM : ∀ x ∈ K, ‖(OMA.Helper.G L (x - z))⁻¹‖ ≤ (C * ε ^ 2)⁻¹ := by
        intro x hx
        have hxe : ε ≤ ‖x - z‖ := by
          have : x ∉ Metric.ball z ε := fun h => hball h hx
          rw [Metric.mem_ball, not_lt, dist_eq_norm] at this
          exact this
        rw [norm_inv]
        apply inv_anti₀ (by positivity)
        refine le_trans ?_ (hlow x (hKD hx))
        gcongr
      have hS : closure (hull D K) ⊆ {y | C * ε ^ 2 ≤ ‖OMA.Helper.G L (y - z)‖} := by
        apply closure_minimal
        · intro y hy
          have h5 := hy.2 _ hf _ hM
          rw [norm_inv] at h5
          exact (inv_le_inv₀ (hpos y hy.1) (by positivity)).1 h5
        · exact isClosed_le continuous_const
            ((hGc.comp (continuous_id.sub continuous_const)).norm)
      have h6 := hS hz
      simp only [Set.mem_setOf_eq, sub_self, map_zero, norm_zero] at h6
      have : 0 < C * ε ^ 2 := by positivity
      linarith
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt (∑ _i : Fin n, R ^ 2), fun y hy => ?_⟩
    have hc : ∀ i, ‖y i‖ ≤ R := by
      intro i
      have := hy.2 (fun x => (EuclideanSpace.proj i : E n →L[ℂ] ℂ) x)
        (EuclideanSpace.proj i : E n →L[ℂ] ℂ).differentiable.differentiableOn R
        (fun x hx => le_trans (PiLp.norm_apply_le x i) (hR x hx))
      simpa using this
    rw [EuclideanSpace.norm_eq]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hc i) 2)
