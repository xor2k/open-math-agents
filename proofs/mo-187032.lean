import OMAStatements.S_mo_187032

open MeasureTheory Set OMA.S_mo_187032

/-- Time changes preserve total mass, and the indicator of zero total mass is discontinuous
along the real multiples of a Dirac measure. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187032.main) := by
  classical
  intro h
  let _ : TopologicalSpace (SignedMeasure unitInterval) := weakStar
  let ξ (μ : SignedMeasure unitInterval) : ℝ := if cumulative μ 1 = 0 then 1 else 0
  have hξ := h {u | IsTimeChange u} (fun _ hu => hu) ξ (by
    intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro u hu _ μ ν hc
    have hu1 : u 1 = 1 := hu.2.2.1
    have hmass : cumulative ν 1 = cumulative μ 1 := by
      simpa only [hu1] using hc 1
    simpa [ξ, hmass] using hε.le)
  let atom : SignedMeasure unitInterval := (Measure.dirac (0 : unitInterval)).toSignedMeasure
  let path (r : ℝ) : SignedMeasure unitInterval := r • atom
  have hpath : Continuous path := by
    apply continuous_induced_rng.2
    apply continuous_pi
    intro f
    change Continuous (fun r : ℝ => ∫ᵛ t, f t ∂<•(r • atom))
    simp only [VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul]
    exact continuous_id.mul continuous_const
  have hI : Iic (1 : unitInterval) = univ :=
    show Iic (⊤ : unitInterval) = univ from Iic_top
  have hmass (r : ℝ) : cumulative (path r) 1 = r := by
    simp [cumulative, hI, path, atom, smul_apply, measureReal_def]
  have hpreimage : (ξ ∘ path) ⁻¹' Ioi (1 / 2 : ℝ) = {0} := by
    ext r
    simp only [mem_preimage, Function.comp_apply, ξ, hmass, mem_Ioi, mem_singleton_iff]
    by_cases hr : r = 0 <;> norm_num [hr]
  exact not_isOpen_singleton (0 : ℝ) (hpreimage ▸ isOpen_Ioi.preimage (hξ.comp hpath))
