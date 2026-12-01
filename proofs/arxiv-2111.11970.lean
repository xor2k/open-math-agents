import OMAStatements.S_arxiv_2111_11970

open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology symmDiff

open OMA.S_arxiv_2111_11970

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11970.main := by
  intro G V _ _ _ _ _ _ _ _ _ _ _ _ μ _ π hcont hsq F hopen hcompact hmono hone hcover
  obtain ⟨⟨v₀, hv₀_mem⟩⟩ := NormedSpace.sphere_nonempty_rclike (E := V) ℂ (r := 1) zero_le_one
  have hv₀ : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀_mem
  let d := mass μ π v₀ v₀ (F 0)
  have hd : Continuous (density π v₀ v₀) :=
    ENNReal.continuous_ofReal.comp (((hcont v₀).inner continuous_const).norm.pow 2)
  have hd_one : density π v₀ v₀ 1 = 1 := by
    simp [density, inner_self_eq_norm_sq_to_K, hv₀]
  have hpos : 0 < d := by
    change 0 < mass μ π v₀ v₀ (F 0)
    rw [mass, withDensity_apply _ (hopen 0).measurableSet, setLIntegral_pos_iff hd.measurable]
    have hopen_support : IsOpen (Function.support (density π v₀ v₀)) :=
      isClosed_singleton.isOpen_compl.preimage hd
    exact (hopen_support.inter (hopen 0)).measure_pos μ ⟨1, by simp [hd_one, hone]⟩
  have hdenom (n : ℕ) : d ≤ mass μ π v₀ v₀ (F n) :=
    measure_mono (hmono (Nat.zero_le n))
  refine ⟨v₀, hv₀, ?_, ?_⟩
  · intro v w
    refine ⟨mass μ π v w univ / d, ENNReal.div_ne_top (hsq v w) hpos.ne', fun n ↦ ?_⟩
    exact ENNReal.div_le_div (measure_mono (subset_univ _)) (hdenom n)
  · intro v w K hK ε hε
    let ν := mass μ π v w
    have hd_fin : d ≠ ∞ := ne_top_of_le_ne_top (hsq v₀ v₀) (measure_mono (subset_univ _))
    have hδ : 0 < ε * d := ENNReal.mul_pos hε.ne' hpos.ne'
    -- adapted from `tendsto_measureReal_tailSet` in proofs/mo-107177.lean
    have htail : Tendsto (fun n ↦ ν (F n)ᶜ) atTop (𝓝 0) := by
      have hinter : (⋂ n, (F n)ᶜ) = ∅ := by
        rw [← compl_iUnion, hcover, compl_univ]
      have hanti : Antitone (fun n ↦ (F n)ᶜ) :=
        fun _ _ h ↦ compl_subset_compl.mpr (hmono h)
      have hfin : ν (F 0)ᶜ ≠ ∞ :=
        ne_top_of_le_ne_top (hsq v w) (measure_mono (subset_univ _))
      have h := tendsto_measure_iInter_atTop (μ := ν)
        (fun n ↦ (hopen n).measurableSet.compl.nullMeasurableSet) hanti ⟨0, hfin⟩
      rwa [hinter, measure_empty] at h
    obtain ⟨m, hm⟩ := (htail.eventually (gt_mem_nhds hδ)).exists
    have hprod : IsCompact (K * closure (F m) * K⁻¹) :=
      (hK.mul (hcompact m)).mul hK.inv
    obtain ⟨N, hN⟩ := hprod.elim_directed_cover F hopen (by rw [hcover]; exact subset_univ _)
      hmono.directed_le
    refine eventually_atTop.mpr ⟨max m N, fun n hn a ha b hb ↦ ?_⟩
    have hsub : F n ∆ shifted (F n) a b ⊆ (F m)ᶜ := by
      intro g hg
      change g ∉ F m
      intro hgm
      have hgn : g ∈ F n := hmono (le_trans (le_max_left _ _) hn) hgm
      have hshift : g ∈ shifted (F n) a b :=
        hmono (le_trans (le_max_right _ _) hn) <| hN <|
          Set.mul_mem_mul (Set.mul_mem_mul hb (subset_closure hgm)) (Set.inv_mem_inv.mpr ha)
      rcases Set.mem_symmDiff.mp hg with h | h
      · exact h.2 hshift
      · exact h.2 hgn
    calc
      ν (F n ∆ shifted (F n) a b) / mass μ π v₀ v₀ (F n) ≤ ν (F m)ᶜ / d :=
        ENNReal.div_le_div (measure_mono hsub) (hdenom n)
      _ ≤ ε := (ENNReal.div_le_iff hpos.ne' hd_fin).2 hm.le
