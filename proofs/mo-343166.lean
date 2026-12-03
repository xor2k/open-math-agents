import OMAStatements.S_mo_343166
import Mathlib

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_343166.main := by
  intro μ hμ
  constructor
  · intro h
    let π₀ : {π : Measure (unitInterval × unitInterval) //
        π.map Prod.fst = μ ∧ π.map Prod.snd = μ} :=
      ⟨μ.prod μ, Measure.fst_prod, Measure.snd_prod⟩
    have h0 : ∫⁻ p, edist p.1 p.2 ∂(μ.prod μ) = 0 :=
      le_antisymm ((le_iSup (fun π : {π : Measure (unitInterval × unitInterval) //
          π.map Prod.fst = μ ∧ π.map Prod.snd = μ} =>
        ∫⁻ p, edist p.1 p.2 ∂π.1) π₀).trans h.le) (zero_le)
    have hed : Measurable (fun p : unitInterval × unitInterval => edist p.1 p.2) :=
      (continuous_fst.edist continuous_snd).measurable
    rw [lintegral_prod _ hed.aemeasurable] at h0
    have haex : ∀ᵐ x ∂μ, ∫⁻ y, edist x y ∂μ = 0 :=
      (lintegral_eq_zero_iff (hed.lintegral_prod_right)).mp h0
    obtain ⟨x, hx⟩ := haex.exists
    have haey : ∀ᵐ y ∂μ, edist x y = 0 :=
      (lintegral_eq_zero_iff (continuous_const.edist continuous_id).measurable).mp hx
    have hcompl : μ ({x}ᶜ) = 0 := by
      change μ {y | ¬ y = x} = 0
      rw [← ae_iff]
      exact haey.mono fun y hy => (edist_eq_zero.mp hy).symm
    refine ⟨x, Measure.ext fun s hs => ?_⟩
    by_cases hxs : x ∈ s
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hxs, Pi.one_apply]
      have hsc : μ sᶜ = 0 :=
        measure_mono_null (t := {x}ᶜ) (fun y hy hyn => hy (hyn ▸ hxs)) hcompl
      have huniv := measure_add_measure_compl (μ := μ) hs
      rw [hsc, add_zero, measure_univ] at huniv
      exact huniv
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hxs]
      exact measure_mono_null (t := {x}ᶜ) (fun y hy hyn => hxs (hyn ▸ hy)) hcompl
  · rintro ⟨x, rfl⟩
    refine le_antisymm (iSup_le fun π => le_of_eq ?_) (zero_le)
    have h1 : ∀ᵐ p ∂π.1, p.1 = x := by
      rw [ae_iff]
      have hmap : π.1 {p | ¬p.1 = x} = (π.1.map Prod.fst) {x}ᶜ :=
        (Measure.map_apply measurable_fst (measurableSet_singleton x).compl).symm
      simpa [π.2.1] using hmap
    have h2 : ∀ᵐ p ∂π.1, p.2 = x := by
      rw [ae_iff]
      have hmap : π.1 {p | ¬p.2 = x} = (π.1.map Prod.snd) {x}ᶜ :=
        (Measure.map_apply measurable_snd (measurableSet_singleton x).compl).symm
      simpa [π.2.2] using hmap
    rw [lintegral_eq_zero_iff (continuous_fst.edist continuous_snd).measurable]
    exact (h1.and h2).mono fun p ⟨hp1, hp2⟩ => by simp [hp1, hp2]
