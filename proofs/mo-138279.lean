import OMAStatements.S_mo_138279
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_138279.main := by
  intro X E _ _ _ _ _ s e hs
  unfold OMA.S_mo_138279.WellPointed
  intro Z _ f p hf hp hp0
  set c : E := (e OnePoint.infty).val with hc
  set v : OnePoint X → E := fun y => (e y).val - c with hvdef
  have hv : Continuous v := (continuous_subtype_val.comp e.continuous).sub continuous_const
  set μ : unitInterval × OnePoint X → ℝ := fun q => max 0 (1 - (q.1:ℝ) / ‖v q.2‖) with hμdef
  have hμ0 : ∀ q, 0 ≤ μ q := fun q => le_max_left _ _
  have hμ1 : ∀ q, μ q ≤ 1 := fun q =>
    max_le zero_le_one (by have := div_nonneg q.1.2.1 (norm_nonneg (v q.2)); linarith)
  set u : unitInterval × OnePoint X → E := fun q => c + μ q • v q.2 with hudef
  have hum : ∀ q, u q ∈ s := by
    intro q
    have := hs (e q.2).2 (a := 1 - μ q) (b := μ q) (by linarith [hμ1 q]) (hμ0 q) (by ring)
    convert this using 1
    simp only [hudef, hvdef]
    module
  have hu : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hq : ‖v q.2‖ = 0
    · have hq0 : v q.2 = 0 := norm_eq_zero.1 hq
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have hz : Filter.Tendsto (fun q' : unitInterval × OnePoint X => ‖v q'.2‖) (nhds q) (nhds 0) := by
        have := ((hv.comp continuous_snd).norm.continuousAt (x := q)).tendsto
        simpa [hq] using this
      refine squeeze_zero (fun _ => norm_nonneg _) (fun q' => ?_) hz
      have : u q' - u q = μ q' • v q'.2 := by simp [hudef, hq0]
      rw [this, norm_smul, Real.norm_of_nonneg (hμ0 q')]
      calc μ q' * ‖v q'.2‖ ≤ 1 * ‖v q'.2‖ := by gcongr; exact hμ1 q'
        _ = _ := one_mul _
    · have h1 : ContinuousAt μ q :=
        Filter.Tendsto.max continuousAt_const (continuousAt_const.sub
          (ContinuousAt.div (continuous_subtype_val.comp continuous_fst).continuousAt
            (hv.comp continuous_snd).norm.continuousAt hq))
      exact continuousAt_const.add (h1.smul (hv.comp continuous_snd).continuousAt)
  have hG : Continuous fun q : unitInterval × OnePoint X => e.symm ⟨u q, hum q⟩ :=
    e.symm.continuous.comp (hu.subtype_mk hum)
  have hA : Continuous fun q : unitInterval × OnePoint X => f (e.symm ⟨u q, hum q⟩) := hf.comp hG
  have hr : Continuous fun q : unitInterval × OnePoint X => ‖v q.2‖ := (hv.comp continuous_snd).norm
  have hB : Continuous fun q : unitInterval × OnePoint X => p (Set.projIcc 0 1 zero_le_one ((q.1:ℝ) - ‖v q.2‖)) :=
    hp.comp (continuous_projIcc.comp ((continuous_subtype_val.comp continuous_fst).sub hr))
  have hinf : v OnePoint.infty = 0 := by simp [hvdef, hc]
  have huc : ∀ q, (q.1:ℝ) = ‖v q.2‖ → u q = c := by
    intro q h
    by_cases h0 : ‖v q.2‖ = 0
    · have : v q.2 = 0 := norm_eq_zero.1 h0
      simp [hudef, this]
    · have : μ q = 0 := by
        simp only [hμdef]; rw [h, div_self h0]; simp
      simp [hudef, this]
  have hGinf : ∀ q, u q = c → e.symm ⟨u q, hum q⟩ = OnePoint.infty := by
    intro q h
    rw [e.symm_apply_eq]
    exact Subtype.ext h
  refine ⟨fun q => if (q.1:ℝ) ≤ ‖v q.2‖ then f (e.symm ⟨u q, hum q⟩)
      else p (Set.projIcc 0 1 zero_le_one ((q.1:ℝ) - ‖v q.2‖)), ?_, ?_, ?_⟩
  · refine Continuous.if_le hA hB (continuous_subtype_val.comp continuous_fst) hr ?_
    intro q h
    rw [hGinf q (huc q h), ← hp0]
    congr 1
    rw [h, sub_self]
    exact (Set.projIcc_left (zero_le_one : (0:ℝ) ≤ 1)).symm
  · intro y
    have hy : ‖v y‖ ≥ 0 := norm_nonneg _
    simp only [Set.Icc.coe_zero, hy, if_true]
    congr 1
    rw [e.symm_apply_eq]
    apply Subtype.ext
    simp [hudef, hμdef, hvdef]
  · intro t
    simp only [hinf, norm_zero]
    by_cases ht : (t:ℝ) ≤ 0
    · rw [if_pos ht]
      have : (t:ℝ) = 0 := le_antisymm ht t.2.1
      have t0 : t = 0 := Subtype.ext this
      rw [hGinf _ (by simp [hudef, hinf]), ← hp0, t0]
    · rw [if_neg ht]
      congr 1
      rw [sub_zero]
      exact Set.projIcc_of_mem _ t.2
