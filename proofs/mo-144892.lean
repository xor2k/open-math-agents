import OMAStatements.S_mo_144892

open MeasureTheory Set OMA.S_mo_144892

private theorem regular_dirac {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [MeasurableSpace Y] [BorelSpace Y] (y : Y) : (Measure.dirac y).Regular where
  outerRegular := by
    intro A _ r hr
    by_cases hy : y ∈ A
    · refine ⟨univ, subset_univ _, isOpen_univ, ?_⟩
      simpa [Measure.dirac_apply_of_mem hy] using hr
    · refine ⟨{y}ᶜ, ?_, isClosed_singleton.isOpen_compl, ?_⟩
      · exact subset_compl_comm.mp (by simpa using hy)
      · simpa [Measure.dirac_apply, hy] using hr
  innerRegular := by
    intro U _ r hr
    have hy : y ∈ U := by
      by_contra hn
      simp [Measure.dirac_apply, hn] at hr
    refine ⟨{y}, singleton_subset_iff.mpr hy, isCompact_singleton, ?_⟩
    simpa [Measure.dirac_apply_of_mem hy] using hr

private theorem unifRegular_dirac_false : UnifRegular (Measure.dirac false) := by
  refine ⟨{{false}}, countable_singleton _, ?_, ?_⟩
  · intro K hK
    obtain rfl := mem_singleton_iff.mp hK
    exact ⟨isCompact_singleton, IsGδ.singleton false⟩
  · intro U _
    refine le_antisymm ?_ (iSup_le fun K => iSup_le fun _ => iSup_le fun h => measure_mono h)
    by_cases h : false ∈ U
    · refine le_iSup_of_le {false} (le_iSup_of_le (mem_singleton _)
        (le_iSup_of_le (singleton_subset_iff.mpr h) ?_))
      simp [Measure.dirac_apply_of_mem h]
    · simp [h]

-- This is the coordinate argument of Ramiro de la Vega (MathOverflow 144929)
-- at the all-false point. Each open neighborhood excludes only finitely many
-- tuples obtained by changing one coordinate of that point.
private theorem countable_excluded_coordinates {ι : Type*} [DecidableEq ι]
    {K : Set (ι → Bool)} (hK : IsGδ K) (hz : (fun _ => false) ∈ K) :
    {i : ι | Function.update (fun _ => false) i true ∉ K}.Countable := by
  obtain ⟨U, hU, rfl⟩ := hK.eq_iInter_nat
  have hfinite (n : ℕ) : {i : ι | Function.update (fun _ => false) i true ∉ U n}.Finite := by
    obtain ⟨F, V, hV, hVU⟩ := isOpen_pi_iff.mp (hU n) _ (mem_iInter.mp hz n)
    refine F.finite_toSet.subset ?_
    intro i hi
    by_contra hn
    apply hi
    apply hVU
    intro j hj
    have hji : j ≠ i := fun e => hn (e ▸ hj)
    simpa [Function.update_of_ne hji] using (hV j hj).2
  have heq : {i : ι | Function.update (fun _ => false) i true ∉ ⋂ n, U n} =
      ⋃ n, {i : ι | Function.update (fun _ => false) i true ∉ U n} := by
    ext i
    simp
  rw [heq]
  exact countable_iUnion fun n => (hfinite n).countable

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144892.main) := by
  classical
  intro h
  let : MeasurableSpace (ℝ → Bool) := borel (ℝ → Bool)
  let : BorelSpace (ℝ → Bool) := ⟨rfl⟩
  let zero : ℝ → Bool := fun _ => false
  let μ : ℝ → Measure Bool := fun _ => Measure.dirac false
  have hproduct : IsProductMeasure μ (Measure.dirac zero) := by
    intro F B _
    by_cases hz : zero ∈ (F : Set ℝ).pi B
    · rw [Measure.dirac_apply_of_mem hz]
      exact (Finset.prod_eq_one fun i hi => Measure.dirac_apply_of_mem (hz i hi)).symm
    · have hex : ∃ i ∈ F, false ∉ B i := by
        simpa only [mem_pi, Finset.mem_coe, zero, not_forall, exists_prop] using hz
      obtain ⟨i, hi, hBi⟩ := hex
      rw [Measure.dirac_apply, indicator_of_notMem hz]
      exact (Finset.prod_eq_zero hi (by simp [μ, hBi])).symm
  obtain ⟨𝒜, hcount, hsets, hsup⟩ :=
    h ℝ (fun _ => Bool) μ (fun _ => ⟨inferInstance, regular_dirac false, unifRegular_dirac_false⟩)
      (Measure.dirac zero) inferInstance (regular_dirac zero) hproduct
  let excluded (K : Set (ℝ → Bool)) : Set ℝ :=
    {i | zero ∈ K ∧ Function.update zero i true ∉ K}
  have hcountExcluded : (⋃ K ∈ 𝒜, excluded K).Countable := by
    refine hcount.biUnion fun K hK => ?_
    by_cases hz : zero ∈ K
    · exact (countable_excluded_coordinates (hsets K hK).2 hz).mono (fun _ hi => hi.2)
    · simp [excluded, hz]
  obtain ⟨i, hi⟩ : ∃ i, i ∉ ⋃ K ∈ 𝒜, excluded K := by
    by_contra! hall
    exact not_countable_univ (hcountExcluded.mono fun i _ => hall i)
  let U : Set (ℝ → Bool) := (fun x => x i) ⁻¹' {false}
  have hU : IsOpen U := (isOpen_discrete _).preimage (continuous_apply i)
  have hmass : Measure.dirac zero U = 1 := Measure.dirac_apply_of_mem (by simp [U, zero])
  have hnull (K : Set (ℝ → Bool)) (hK : K ∈ 𝒜) (hKU : K ⊆ U) :
      Measure.dirac zero K = 0 := by
    have hn : zero ∉ K := by
      intro hz
      have hupdate : Function.update zero i true ∈ K := by
        by_contra hn
        exact hi (mem_iUnion₂.mpr ⟨K, hK, hz, hn⟩)
      simpa [U] using hKU hupdate
    simp [Measure.dirac_apply, hn]
  have hzero : (⨆ K ∈ 𝒜, ⨆ (_ : K ⊆ U), Measure.dirac zero K) = 0 := by
    simpa only [ENNReal.iSup_eq_zero] using hnull
  exact one_ne_zero (hmass.symm.trans ((hsup U hU).trans hzero))
