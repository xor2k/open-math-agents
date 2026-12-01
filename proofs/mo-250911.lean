import OMAStatements.S_mo_250911

open MeasureTheory OMA.S_mo_250911
open scoped ENNReal BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_250911.main := by
  intro d N f φ hf hφ hsymm _
  let μ := configMeasure d N
  let ν := μ.withDensity f
  have hφeval (i : Fin (N + 1)) : Measurable (fun ω : Config d N => φ (ω i)) :=
    hφ.comp (measurable_pi_apply i)
  have hDensity (i : Fin (N + 1)) :
      (∫⁻ ω, φ (ω i) ∂ν) = ∫⁻ ω, f ω * φ (ω i) ∂μ :=
    lintegral_withDensity_eq_lintegral_mul μ hf (hφeval i)
  have hEqual (i : Fin (N + 1)) :
      (∫⁻ ω, φ (ω i) ∂ν) = ∫⁻ ω, φ (ω 0) ∂ν := by
    let σ := Equiv.swap (0 : Fin (N + 1)) i
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (N + 1) => Phase d) σ
    have he : MeasurePreserving e μ μ :=
      measurePreserving_piCongrLeft (fun _ => (volume : Measure (Phase d))) σ
    rw [hDensity i, hDensity 0,
      (he.symm e).lintegral_map_equiv (fun ω => f ω * φ (ω i)) e.symm]
    refine lintegral_congr fun ω => ?_
    change f (ω ∘ σ) * φ (ω (σ i)) = f ω * φ (ω 0)
    rw [hsymm σ ω, Equiv.swap_apply_right]
  change (∫⁻ ω, empirical φ ω ∂ν) = _
  unfold empirical
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hφeval i),
    lintegral_finsetSum _ (fun i _ => hφeval i)]
  simp only [hEqual, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Nat.succ_ne_zero N)
    (ENNReal.natCast_ne_top _), one_mul, hDensity 0]
  let ρ := Measure.pi (fun _ : Fin N => (volume : Measure (Phase d)))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Phase d) 0
  have he : MeasurePreserving e μ ((volume : Measure (Phase d)).prod ρ) :=
    measurePreserving_piFinSuccAbove (fun _ => (volume : Measure (Phase d))) 0
  have heCons (z : Phase d) (rest : Fin N → Phase d) : e.symm (z, rest) = Fin.cons z rest :=
    Fin.insertNth_zero' z rest
  have hProduct : Measurable (fun p => f (e.symm p) * φ (e.symm p 0)) :=
    (hf.fun_mul (hφeval 0)).comp e.symm.measurable
  rw [(he.symm e).lintegral_map_equiv _ e.symm, lintegral_prod _ hProduct.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hSection : Measurable (fun rest : Fin N → Phase d => f (Fin.cons z rest)) := by
    have hm : Measurable (fun rest : Fin N → Phase d => f (e.symm (z, rest))) :=
      (hf.comp e.symm.measurable).comp (measurable_const.prodMk measurable_id)
    simpa only [heCons] using hm
  simp only [heCons, Fin.cons_zero, lintegral_mul_const _ hSection, firstMarginal]
  exact mul_comm _ _
