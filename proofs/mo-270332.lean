import OMAStatements.S_mo_270332

open OMA.S_mo_270332
open scoped Manifold ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_270332.main := by
  constructor
  · intro E _ _ _ H _ I M _ _ _ _ _ F _ _ V _ _ _ _ _ _ ι U hU hcov s hs hc
    obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU
      (fun x _ => Set.mem_iUnion.2 (hcov x))
    have hmem : ∀ k x, ρ k x ≠ 0 → x ∈ U k := fun k x h => hρ k (subset_tsupport _ h)
    have hfin : ∀ x, (Function.support fun k => ρ k x).Finite := fun x =>
      ρ.locallyFinite.point_finite x
    have hsum : ∀ x, ∑ᶠ k, ρ k x = 1 := fun x => ρ.sum_eq_one (Set.mem_univ x)
    have hfs : ∀ j x, (Function.support fun k => ρ k x • s k j x).Finite := fun j x =>
      (hfin x).subset (fun k hk => by
        intro h
        apply hk
        show ρ k x • s k j x = 0
        rw [show ρ k x = 0 from h, zero_smul])
    refine ⟨fun j x => ∑ᶠ k, ρ k x • s k j x, ?_, ?_⟩
    · intro j x hx
      apply ContMDiffAt.contMDiffWithinAt
      apply ContMDiffAt.finsum_section_of_locallyFinite
      · refine ρ.locallyFinite.subset (fun k y hy => ?_)
        intro h
        apply hy
        rw [show ρ k y = 0 from h, zero_smul]
      · intro k
        by_cases hk : x ∈ tsupport (ρ k)
        · have h1 : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
              (fun y => Bundle.TotalSpace.mk' F y (s k j y)) x :=
            (hs k j).contMDiffAt (((hU k).inter (hU j)).mem_nhds ⟨hρ k hk, hx⟩)
          exact ContMDiffAt.smul_section (ρ k).contMDiff.contMDiffAt h1
        · have h0 : ∀ᶠ y in 𝓝 x, ρ k y = 0 := notMem_tsupport_iff_eventuallyEq.1 hk
          have hz : ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
              (fun y => Bundle.TotalSpace.mk' F y (0 : V y)) x :=
            (Bundle.contMDiff_zeroSection ℝ V).contMDiffAt
          refine hz.congr_of_eventuallyEq (h0.mono fun y hy => ?_)
          show Bundle.TotalSpace.mk' F y (ρ k y • s k j y) = Bundle.TotalSpace.mk' F y (0 : V y)
          rw [hy, zero_smul]
    · intro i j x hi hj
      show s i j x = (∑ᶠ k, ρ k x • s k j x) - ∑ᶠ k, ρ k x • s k i x
      rw [← finsum_sub_distrib (hfs j x) (hfs i x)]
      have : (fun k => ρ k x • s k j x - ρ k x • s k i x) = fun k => ρ k x • s i j x := by
        funext k
        by_cases h : ρ k x = 0
        · simp [h]
        · rw [← smul_sub, hc k i j x (hmem k x h) hi hj, add_sub_cancel_left]
      rw [this, ← finsum_smul' (hfin x), hsum x, one_smul]
  · rintro ⟨a, b, ha, hb, h⟩
    have key : ∀ z : ℂ, z ≠ 0 → b z⁻¹ = -z - a z * z ^ 2 := by
      intro z hz
      have h1 := congrArg TrivSqZeroExt.snd (h z hz)
      simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_one, add_zero, zero_add, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h1
      field_simp at h1
      simp only [one_div, mul_zero] at h1
      linear_combination h1
    have hlim : Filter.Tendsto b (Filter.cocompact ℂ) (𝓝 0) := by
      have h2 : Filter.Tendsto (fun z : ℂ => -z - a z * z ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        have hcont : Continuous (fun z : ℂ => -z - a z * z ^ 2) := by
          have := ha.continuous
          fun_prop
        have := hcont.tendsto 0
        simp at this
        exact this.mono_left nhdsWithin_le_nhds
      have h3 : Filter.Tendsto (fun w : ℂ => w⁻¹) (Filter.cocompact ℂ) (𝓝[≠] 0) := by
        rw [← Metric.cobounded_eq_cocompact]
        exact Filter.tendsto_inv₀_cobounded'
      refine (h2.comp h3).congr' ?_
      have : ∀ᶠ w : ℂ in Filter.cocompact ℂ, w ≠ 0 :=
        (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
      refine this.mono fun w hw => ?_
      have := key w⁻¹ (inv_ne_zero hw)
      rw [inv_inv] at this
      exact this.symm
    have hb0 : ∀ w, b w = 0 := fun w => hb.apply_eq_of_tendsto_cocompact w hlim
    have h4 : ∀ z : ℂ, z ≠ 0 → a z * z = -1 := by
      intro z hz
      have := key z hz
      rw [hb0] at this
      have h5 : z * (a z * z + 1) = 0 := by linear_combination this
      have := (mul_eq_zero.1 h5).resolve_left hz
      linear_combination this
    have h6 : Filter.Tendsto (fun z : ℂ => a z * z) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun z : ℂ => a z * z) := ha.continuous.mul continuous_id
      have := hcont.tendsto 0
      simp at this
      exact this.mono_left nhdsWithin_le_nhds
    have h7 : Filter.Tendsto (fun z : ℂ => a z * z) (𝓝[≠] 0) (𝓝 (-1)) := by
      refine tendsto_const_nhds.congr' ?_
      exact eventually_mem_nhdsWithin.mono fun z hz => (h4 z hz).symm
    have := tendsto_nhds_unique h6 h7
    norm_num at this
