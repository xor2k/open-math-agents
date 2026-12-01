import OMAStatements.S_mo_277478

/-!
Disintegrating the joint law of `(total x, x)` over the coordinate sum yields a
Markov conditional kernel on `Fin n → ℝ`, which is represented as a measurable
function of an independent uniform variable on `[0, 1]` and corrected on a null
set so that its coordinate sum matches the prescribed input everywhere.
-/

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_277478.main := by
  intro n μ hμ hn
  have : Nonempty (Fin n → ℝ) := inferInstance
  have h_total : Measurable (OMA.S_mo_277478.total (n := n)) :=
    Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
  let g : (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun x => (OMA.S_mo_277478.total x, x)
  have hg_meas : Measurable g := h_total.prodMk measurable_id
  let ρ : Measure (ℝ × (Fin n → ℝ)) := μ.map g
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hg_meas.aemeasurable
  have hρ_fst : ρ.fst = μ.map OMA.S_mo_277478.total := by
    rw [Measure.fst, Measure.map_map measurable_fst hg_meas]
    rfl
  have hρ_snd : ρ.map Prod.snd = μ := by
    rw [Measure.map_map measurable_snd hg_meas]
    exact Measure.map_id
  let κ : Kernel ℝ (Fin n → ℝ) := ρ.condKernel
  have hdis : ρ.fst ⊗ₘ κ = ρ := Measure.IsCondKernel.disintegrate
  obtain ⟨f, hf_meas, hf_map⟩ := ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval κ
  have h_unif_prob : IsProbabilityMeasure OMA.S_mo_277478.uniformUnit := by
    constructor
    rw [OMA.S_mo_277478.uniformUnit, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]
  have h_proj_map :
      OMA.S_mo_277478.uniformUnit.map (Set.projIcc (0 : ℝ) 1 zero_le_one) = (volume : Measure I) := by
    have h_coe : (volume : Measure I).map Subtype.val = OMA.S_mo_277478.uniformUnit := by
      simpa [OMA.S_mo_277478.uniformUnit] using unitInterval.measurePreserving_coe.map_eq
    rw [← h_coe, Measure.map_map continuous_projIcc.measurable measurable_subtype_coe]
    have h_id : Set.projIcc (0 : ℝ) 1 zero_le_one ∘ Subtype.val = id := by
      funext x
      exact Set.projIcc_val zero_le_one x
    rw [h_id, Measure.map_id]
  let split0 : ℝ × ℝ → (Fin n → ℝ) := fun p => f p.1 (Set.projIcc (0 : ℝ) 1 zero_le_one p.2)
  have h_split0_meas : Measurable split0 :=
    hf_meas.comp (measurable_fst.prodMk ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).measurable.comp measurable_snd))
  have h_slice : ∀ y : ℝ, OMA.S_mo_277478.uniformUnit.map (fun u => split0 (y, u)) = κ y := by
    intro y
    have h_comp : (fun u => split0 (y, u)) = (f y) ∘ Set.projIcc (0 : ℝ) 1 zero_le_one := rfl
    rw [h_comp, ← Measure.map_map hf_meas.of_uncurry_left continuous_projIcc.measurable, h_proj_map,
      hf_map y]
  let ν : Measure (ℝ × ℝ) := (μ.map OMA.S_mo_277478.total).prod OMA.S_mo_277478.uniformUnit
  let Φ : ℝ × ℝ → ℝ × (Fin n → ℝ) := fun p => (p.1, split0 p)
  have hΦ_meas : Measurable Φ := measurable_fst.prodMk h_split0_meas
  have hΦ_map : ν.map Φ = ρ := by
    ext s hs
    rw [Measure.map_apply hΦ_meas hs, Measure.prod_apply (hΦ_meas hs)]
    have h_pre : ∀ y : ℝ,
        OMA.S_mo_277478.uniformUnit (Prod.mk y ⁻¹' (Φ ⁻¹' s)) = κ y (Prod.mk y ⁻¹' s) := by
      intro y
      let f_y : ℝ → Fin n → ℝ := fun u => split0 (y, u)
      have hf_y : Measurable f_y := h_split0_meas.comp measurable_prodMk_left
      have h_eq : Prod.mk y ⁻¹' (Φ ⁻¹' s) = f_y ⁻¹' (Prod.mk y ⁻¹' s) := rfl
      rw [h_eq, ← Measure.map_apply hf_y (hs.preimage measurable_prodMk_left)]
      exact congrFun (congrArg DFunLike.coe (h_slice y)) (Prod.mk y ⁻¹' s)
    simp_rw [h_pre]
    rw [← Measure.compProd_apply hs, ← hρ_fst, hdis]
  have h_ae : ∀ᵐ p ∂ν, OMA.S_mo_277478.total (split0 p) = p.1 := by
    let A : Set (ℝ × (Fin n → ℝ)) := {q | OMA.S_mo_277478.total q.2 ≠ q.1}
    have hA : MeasurableSet A := (measurableSet_eq_fun (h_total.comp measurable_snd) measurable_fst).compl
    rw [ae_iff]
    have h_set : {p : ℝ × ℝ | ¬ OMA.S_mo_277478.total (split0 p) = p.1} = Φ ⁻¹' A := rfl
    rw [h_set, ← Measure.map_apply hΦ_meas hA, hΦ_map, Measure.map_apply hg_meas hA]
    have h_empty : g ⁻¹' A = ∅ := by
      ext x
      simp [A, g]
    rw [h_empty, measure_empty]
  let idx0 : Fin n := ⟨0, hn⟩
  let fallback : ℝ × ℝ → (Fin n → ℝ) := fun p => Function.update 0 idx0 p.1
  have h_fallback_meas : Measurable fallback := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases hi : i = idx0
    · subst hi
      simp only [fallback, Function.update_self]
      exact measurable_fst
    · simp only [fallback, Function.update_of_ne hi, Pi.zero_apply]
      exact measurable_const
  let split : ℝ × ℝ → (Fin n → ℝ) :=
    fun p => if OMA.S_mo_277478.total (split0 p) = p.1 then split0 p else fallback p
  have h_split_meas : Measurable split :=
    Measurable.ite (measurableSet_eq_fun (h_total.comp h_split0_meas) measurable_fst)
      h_split0_meas h_fallback_meas
  refine ⟨split, h_split_meas, ?_, ?_⟩
  · intro y u
    dsimp [split]
    split_ifs with h
    · exact h
    · dsimp [OMA.S_mo_277478.total, fallback]
      rw [Finset.sum_eq_single idx0]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
  · have h_ae_eq : split =ᵐ[ν] split0 := h_ae.mono fun p hp => by simp [split, hp]
    rw [Measure.map_congr h_ae_eq]
    have h_comp : split0 = Prod.snd ∘ Φ := rfl
    rw [h_comp, ← Measure.map_map measurable_snd hΦ_meas, hΦ_map, hρ_snd]
