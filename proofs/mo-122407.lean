import OMAStatements.S_mo_122407

open MeasureTheory ProbabilityTheory OMA.S_mo_122407 Set Filter
open scoped ENNReal Topology

namespace CoareaAux

lemma line {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {s : Set ℝ}
    (hs : MeasurableSet s) (hz : volume s = 0) :
    ∀ᵐ t ∂volume, f t ∈ s → deriv f t = 0 := by
  have hd := hf.continuous_deriv le_rfl
  let A := {t | f t ∈ s ∧ deriv f t ≠ 0}
  have hm : MeasurableSet A :=
    (hs.preimage hf.continuous.measurable).inter (measurableSet_eq_fun hd.measurable
      measurable_const).compl
  suffices volume A = 0 by simpa [ae_iff, A] using this
  refine measure_null_of_locally_null A fun x hx => ?_
  obtain ⟨U, hU, ho, hxU⟩ := mem_nhds_iff.mp
    (((hf.contDiffAt (x := x)).hasStrictDerivAt one_ne_zero).eventually_left_inverse hx.2)
  refine ⟨U ∩ A, inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxU))
    self_mem_nhdsWithin, ?_⟩
  have hi : InjOn f (U ∩ A) := by
    intro a ha b hb hab
    have ea := hU ha.1
    have eb := hU hb.1
    exact ea.symm.trans ((congrArg _ hab).trans eb)
  have he := lintegral_image_eq_lintegral_abs_deriv_mul (ho.measurableSet.inter hm)
    (fun t _ => ((hf.differentiable one_ne_zero t).hasDerivAt).hasDerivWithinAt) hi
    (fun _ => 1)
  have hn : volume (f '' (U ∩ A)) = 0 :=
    measure_mono_null (by rintro _ ⟨t, ht, rfl⟩; exact ht.2.1) hz
  simp only [setLIntegral_one, hn, mul_one] at he
  have he' := (lintegral_eq_zero_iff hd.abs.measurable.ennreal_ofReal).mp he.symm
  have hh : ∀ᵐ t ∂volume.restrict (U ∩ A), False := by
    filter_upwards [he', ae_restrict_mem (ho.measurableSet.inter hm)] with t ht ht'
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr ht'.2.2)).ne' ht
  simpa [ae_iff] using hh

variable {n : ℕ} {u : Point n → ℝ}

lemma direction (hu : ContDiff ℝ 1 u) {s : Set ℝ} (hs : MeasurableSet s)
    (hz : volume s = 0) (v : Point n) :
    ∀ᵐ x ∂volume, u x ∈ s → fderiv ℝ u x v = 0 := by
  let P := fun x : Point n => u x ∈ s → fderiv ℝ u x v = 0
  have hm : MeasurableSet {x | P x} := by
    simp only [P, imp_iff_not_or]
    exact (hs.preimage hu.continuous.measurable).compl.union
      (measurableSet_eq_fun ((hu.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).measurable measurable_const)
  have h : ∀ᵐ x ∂volume, ∀ᵐ t : ℝ ∂volume, P (x + t • v) := by
    refine ae_of_all _ fun x => ?_
    have hc : ContDiff ℝ 1 (fun t : ℝ => x + t • v) := by fun_prop
    filter_upwards [line (hu.comp hc) hs hz] with t ht
    have hd : HasDerivAt (fun r : ℝ => x + r • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have he := ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hd).deriv
    exact fun hx => he.symm.trans (ht hx)
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm (p := fun x t => P (x + t • v))
    (hm.preimage (show Measurable (fun z : Point n × ℝ => z.1 + z.2 • v)
      by fun_prop))).mp h).exists
  simpa only [neg_add_cancel_right, add_neg_cancel_right, P] using
    (measurePreserving_add_right volume (-(t • v))).quasiMeasurePreserving.ae ht

lemma splitMeasure (ρ : Measure (ℝ × Point n)) [SigmaFinite ρ]
    (hρ : ρ.fst ≪ volume) :
    ∃ κ : Kernel ℝ (Point n), IsSFiniteKernel κ ∧ volume ⊗ₘ κ = ρ := by
  obtain ⟨ν, hν, h₁, h₂⟩ := exists_isFiniteMeasure_absolutelyContinuous ρ
  have hn : ν.fst ≪ volume := (h₂.map measurable_fst).trans hρ
  let κ := ν.condKernel
  let μ := (volume : Measure ℝ) ⊗ₘ κ
  have : SigmaFinite μ := by
    apply SigmaFinite.of_map μ measurable_fst.aemeasurable
    change SigmaFinite ((volume ⊗ₘ κ).fst)
    rw [Measure.fst_compProd]
    infer_instance
  have hac : ρ ≪ μ := by
    apply h₁.trans
    have h := hn.compProd_left ν.condKernel
    rw [Measure.disintegrate] at h
    exact h
  let f := fun t x => ENNReal.ofReal ((ρ.rnDeriv μ (t, x)).toReal)
  have hf : Measurable (Function.uncurry f) :=
    (Measure.measurable_rnDeriv ρ μ).ennreal_toReal.ennreal_ofReal
  have hk : IsSFiniteKernel (κ.withDensity f) :=
    Kernel.IsSFiniteKernel.withDensity κ (fun _ _ => ENNReal.ofReal_ne_top)
  refine ⟨κ.withDensity f, hk, ?_⟩
  rw [Measure.compProd_withDensity hf, ← Measure.withDensity_rnDeriv_eq ρ μ hac]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top ρ μ] with p hp
  exact ENNReal.ofReal_toReal hp.ne

end CoareaAux

theorem OMA.solution : type_of% @OMA.S_mo_122407.main := by
  intro n k X hX _ u hu
  let J := horizontalJacobian X u
  have hj : Measurable J := by
    have hc (i : Fin k) : Continuous (fun x => fderiv ℝ u x (X i x)) :=
      (hu.continuous_fderiv one_ne_zero).clm_apply (hX i).continuous
    unfold J horizontalJacobian
    exact (Real.continuous_sqrt.comp (continuous_finsetSum _ (fun i _ =>
      (hc i).pow 2))).measurable.ennreal_ofReal
  let μ := volume.withDensity J
  have hμ : SigmaFinite μ :=
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
  let g := fun x => (u x, x)
  have hg : Measurable g := hu.continuous.measurable.prodMk measurable_id
  have hr : SigmaFinite (μ.map g) :=
    (hg.measurableEmbedding (fun _ _ h => congrArg Prod.snd h)).sigmaFinite_map
  have hac : (μ.map g).fst ≪ volume := by
    apply Measure.AbsolutelyContinuous.mk
    intro s hs hz
    rw [Measure.fst, Measure.map_map measurable_fst hg,
      Measure.map_apply (measurable_fst.comp hg) hs]
    suffices ∀ᵐ x ∂μ, u x ∉ s by
      simpa only [ae_iff, not_not, preimage, Function.comp_apply, g] using this
    apply (ae_withDensity_iff hj).mpr
    filter_upwards [ae_all_iff.mpr (fun i : Fin n =>
      CoareaAux.direction hu hs hz (Pi.basisFun ℝ (Fin n) i))] with x hx
    intro hn hxs
    have he : fderiv ℝ u x = 0 := by
      apply ContinuousLinearMap.coe_injective
      exact (Pi.basisFun ℝ (Fin n)).ext (fun i => hx i hxs)
    exact hn (by simp [J, horizontalJacobian, he])
  obtain ⟨σ, hσ, he⟩ := CoareaAux.splitMeasure _ hac
  refine ⟨σ, hσ, ?_, ?_, he⟩
  · apply Measure.ae_ae_of_ae_compProd (p := fun p => u p.2 = p.1 ∧ 0 < J p.2)
    rw [he]
    apply (ae_map_iff hg.aemeasurable (by
      exact (measurableSet_eq_fun (hu.continuous.measurable.comp measurable_snd)
        measurable_fst).inter (measurableSet_lt measurable_const
          (hj.comp measurable_snd)))).mpr
    exact (ae_withDensity_iff hj).mpr (ae_of_all _ fun _ h => ⟨rfl, pos_iff_ne_zero.mpr h⟩)
  · intro w hw
    have hm : Measurable (fun p : ℝ × Point n => w p.2) := hw.comp measurable_snd
    rw [← Measure.lintegral_compProd (κ := σ) hm, he, lintegral_map hm hg]
    change _ = ∫⁻ x, w x ∂volume.withDensity J
    rw [lintegral_withDensity_eq_lintegral_mul _ hj hw]
    exact lintegral_congr_ae (ae_of_all _ fun x => mul_comm (w x) (J x))
