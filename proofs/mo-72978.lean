import OMAStatements.S_mo_72978
import Mathlib

namespace OMA.P72978
open MeasureTheory ProbabilityTheory

theorem sol :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [PolishSpace G] [MeasurableMul₂ G] [MeasurableInv G]
      (P : MeasureTheory.Measure G) [MeasureTheory.IsProbabilityMeasure P],
      (∀ x : G, OMA.S_mo_72978.leftTranslate G P x ≪ P) →
      (∀ x : G, OMA.S_mo_72978.rightTranslate G P x ≪ P) →
      ∃ Φ : G × G → ℝ,
        (∀ p : G × G, 0 ≤ Φ p) ∧
        Measurable Φ ∧
        ∀ x : G,
          (fun y : G => Φ (x, y)) =ᵐ[P]
            (fun y : G => ((OMA.S_mo_72978.leftTranslate G P x).rnDeriv P y).toReal) := by
  intro G _ _ _ _ _ _ _ P _ _ _
  have hf : Measurable (fun p : G × G => p.1⁻¹ * p.2) := by fun_prop
  let κ : Kernel G G := (Kernel.deterministic id measurable_id ×ₖ Kernel.const G P).map
    (fun p : G × G => p.1⁻¹ * p.2)
  have hκ : ∀ x, κ x = OMA.S_mo_72978.leftTranslate G P x := by
    intro x
    simp only [κ, OMA.S_mo_72978.leftTranslate]
    rw [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
    rfl
  have : IsFiniteKernel κ := by
    simp only [κ]; infer_instance
  refine ⟨fun p => (κ.rnDeriv (Kernel.const G P) p.1 p.2).toReal, fun p => ENNReal.toReal_nonneg,
    (Kernel.measurable_rnDeriv κ _).ennreal_toReal, fun x => ?_⟩
  have h := Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := Kernel.const G P) (a := x)
  rw [Kernel.const_apply, hκ x] at h
  filter_upwards [h] with y hy
  simp [hy]

end OMA.P72978

theorem OMA.solution : type_of% @OMA.S_mo_72978.main := OMA.P72978.sol
