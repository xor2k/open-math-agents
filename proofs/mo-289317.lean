import OMAStatements.S_mo_289317

open OMA.S_mo_289317
open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal BigOperators

lemma oma_mo289317_range_of_finite {U : Type} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] (e : HilbertBasis ℕ ℝ U)
    (v : ℕ → ℝ≥0) (S : U →L[ℝ] U)
    (hS : ∀ x i, e.repr (S x) i = Real.sqrt (v i) * e.repr x i)
    (hf : {i | 0 < v i}.Finite) (y : U)
    (hy : ∀ i, v i = 0 → e.repr y i = 0) : y ∈ range S := by
  classical
  let c (i : ℕ) := e.repr y i / Real.sqrt (v i)
  let x : U := ∑ i ∈ hf.toFinset, c i • e i
  have hx (j : ℕ) : e.repr x j = if j ∈ hf.toFinset then c j else 0 := by
    dsimp only [x]
    simp only [map_sum, map_smul, HilbertBasis.repr_self]
    rw [lp.coeFn_sum]
    change (∑ i ∈ hf.toFinset, (fun k : ℕ => c i * lp.single (E := fun _ : ℕ => ℝ) 2 i (1 : ℝ) k)) j = _
    rw [Finset.sum_apply]
    simp [lp.single_apply, Pi.single_apply, mul_ite]
  refine ⟨x, e.repr.injective ?_⟩
  ext j
  change e.repr (S x) j = e.repr y j
  rw [hS, hx]
  by_cases hj : 0 < v j
  · have hm : j ∈ hf.toFinset := hf.mem_toFinset.mpr hj
    have hne : Real.sqrt (v j) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hj)
    rw [if_pos hm]
    dsimp only [c]
    field_simp
  · have hz : v j = 0 := le_antisymm (le_of_not_gt hj) zero_le
    simp [hz, hy j hz]

lemma oma_mo289317_gaussian_tail (t : ℝ≥0) (ht : t ≠ 0) :
    0 < gaussianReal 0 t (Ioi 1) := by
  rw [gaussianReal_apply 0 ht, lintegral_pos_iff_support]
  · have hs : Function.support (gaussianPDF 0 t) = univ := by
      ext x
      simp [(gaussianPDF_pos 0 ht x).ne']
    rw [hs, Measure.restrict_apply MeasurableSet.univ]
    simp
  · fun_prop

lemma oma_mo289317_eventual_small
    (z : lp (fun _ : ℕ => ℝ) 2) {k : ℕ → ℕ} (hk : Function.Injective k) :
    ∀ᶠ n in atTop, z (k n) < 1 := by
  have hs : Summable (fun i => ‖z i‖ ^ (2 : ℝ)) := by
    simpa using (lp.memℓp z).summable (by norm_num : 0 < (2 : ENNReal).toReal)
  have hc := (hs.comp_injective hk).tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at hc
  have h := hc.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [h] with n hn
  have hn' : |z (k n)| ^ 2 < 1 := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_two] using hn
  nlinarith [le_abs_self (z (k n)), sq_nonneg (|z (k n)| - 1)]

lemma oma_mo289317_indep_preimage {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} (h : iIndepFun X μ)
    (s : Set ℝ) (hs : MeasurableSet s) :
    iIndepSet (fun n => X n ⁻¹' s) μ := by
  rw [iIndepSet_iff]
  intro I f hf
  apply (iIndepFun_iff (fun _ : ℕ => borel ℝ) X μ).mp h I
  intro i hi
  refine MeasurableSpace.generateFrom_le ?_ (f i) (hf i hi)
  intro B hB
  have hB' : B = X i ⁻¹' s := by simpa using hB
  exact ⟨s, hs, hB'.symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_289317.main := by
  classical
  intro U Ω _ _ _ _ _ _ μ _ e v hv S hS W hW
  have hout : {i | 0 < v i}.Infinite → ∀ t > 0, ∀ᵐ ω ∂μ, W t ω ∉ range S := by
    intro hi t ht
    let j := Set.Infinite.natEmbedding {i | 0 < v i} hi
    let k (n : ℕ) : ℕ := (j n).val
    have hk : Function.Injective k := Subtype.val_injective.comp j.injective
    let X (n : ℕ) : Ω → ℝ := normalizedCoordinate e v W (k n) t
    let A (n : ℕ) : Set Ω := X n ⁻¹' Ioi 1
    have hX (n : ℕ) : HasLaw (X n) (gaussianReal 0 t) μ :=
      (hW.coordinate_brownian (k n) (j n).property).toIsPreBrownianReal.hasLaw_eval t
    have hm (n : ℕ) : Measurable (X n) := by
      have hcoord : Continuous (fun x : U => e.repr x (k n)) := by
        simp only [HilbertBasis.repr_apply_apply]
        fun_prop
      exact (hcoord.measurable.comp (hW.measurable_eval t)).div_const _
    have hA (n : ℕ) : MeasurableSet (A n) := (hm n) measurableSet_Ioi
    have hIX : iIndepFun X μ := (hW.independent_eval t).precomp j.injective
    have hIA : iIndepSet A μ := oma_mo289317_indep_preimage hIX _ measurableSet_Ioi
    have hμA (n : ℕ) : μ (A n) = gaussianReal 0 t (Ioi 1) :=
      (hX n).measure_eq (p := fun x => x ∈ Ioi 1) measurableSet_Ioi
    have hsum : ∑' n, μ (A n) = ⊤ := by
      simp only [hμA]
      exact ENNReal.tsum_const_eq_top_of_ne_zero (oma_mo289317_gaussian_tail t ht.ne').ne'
    have hfull := measure_limsup_eq_one hA hIA hsum
    have hlim : MeasurableSet (limsup A atTop) := by
      rw [Filter.limsup_eq_iInf_iSup_of_nat]
      exact MeasurableSet.iInter fun n =>
        MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ : n ≤ m => hA m
    have hae : ∀ᵐ ω ∂μ, ω ∈ limsup A atTop :=
      (ae_mem_iff_measure_eq hlim.nullMeasurableSet).mpr (by simpa using hfull)
    filter_upwards [hae] with ω hω
    rintro ⟨x, hx⟩
    have heq (n : ℕ) : X n ω = e.repr x (k n) := by
      dsimp only [X, normalizedCoordinate]
      rw [← hx, hS]
      have hpos : 0 < v (k n) := (j n).property
      have hs : Real.sqrt (v (k n)) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (by exact_mod_cast hpos)
      field_simp
    have hsmall := oma_mo289317_eventual_small (e.repr x) hk
    have hnot : ∀ᶠ n in atTop, ω ∉ A n := by
      filter_upwards [hsmall] with n hn
      change ¬ (1 < X n ω)
      rw [heq]
      exact not_lt_of_ge hn.le
    exact (mem_limsup_iff_frequently_mem.mp hω) hnot
  refine ⟨⟨?_, ?_⟩, hout⟩
  · intro hae
    by_contra hn
    have hnone := hout (show {i | 0 < v i}.Infinite from hn) 1 zero_lt_one
    have hfalse : ∀ᵐ (_ : Ω) ∂μ, False := by
      filter_upwards [hae, hnone] with ω hw hn'
      exact hn' (hw 1)
    simp [ae_iff] at hfalse
  · intro hf
    filter_upwards [hW.zero_coordinates] with ω hω
    intro t
    exact oma_mo289317_range_of_finite e v S hS hf (W t ω) (hω t)
