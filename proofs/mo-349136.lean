import OMAStatements.S_mo_349136

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OMA.S_mo_349136

private theorem abs_sub_measureReal_le_one {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Set X) :
    |μ.real s - ν.real s| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · linarith [measureReal_nonneg (μ := μ) (s := s), measureReal_le_one (μ := ν) (s := s)]
  · linarith [measureReal_nonneg (μ := ν) (s := s), measureReal_le_one (μ := μ) (s := s)]

private theorem tv_le_one {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tv μ ν ≤ 1 := by
  let : Nonempty {s : Set X // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  exact ciSup_le fun s => abs_sub_measureReal_le_one μ ν s

/-- A common summand cancels in the difference on every measurable set.
Adapted from `htv` in `mo-260186.lean`. -/
private theorem tv_smul_add_le {X : Type*} [MeasurableSpace X]
    (μ ν ρ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsFiniteMeasure ρ] {a : ℝ≥0∞} (ha : a ≠ ∞) :
    tv (a • μ + ρ) (a • ν + ρ) ≤ a.toReal * tv μ ν := by
  let : Nonempty {s : Set X // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  let := Measure.smul_finite μ ha
  let := Measure.smul_finite ν ha
  unfold tv
  refine ciSup_le fun s => ?_
  rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
    measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [measureReal_ennreal_smul_apply,
    add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  gcongr
  exact le_ciSup (f := fun t : {t : Set X // MeasurableSet t} => |μ.real t - ν.real t|)
    ⟨1, Set.forall_mem_range.mpr fun t => abs_sub_measureReal_le_one μ ν t⟩ s

end OMA.S_mo_349136

open OMA.S_mo_349136

theorem OMA.solution : type_of% @OMA.S_mo_349136.main := by
  intro X _ _ _ _ _ ε δ hε hδ hδ₁
  let z : X := Classical.choice inferInstance
  let a := ENNReal.ofReal (1 - δ)
  let b := ENNReal.ofReal δ
  let ρ := b • Measure.dirac z
  let K : Kernel X X := ⟨fun x => a • Kernel.id x + ρ, by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact (measurable_const.mul (Kernel.measurable_coe Kernel.id hs)).add measurable_const⟩
  have ha : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hδ₁.le) hδ, sub_add_cancel, ENNReal.ofReal_one]
  have hρ : ρ Set.univ = b := by simp [ρ]
  have hrow (x : X) : K x = a • Measure.dirac x + ρ := by
    change a • Kernel.id x + ρ = _
    rw [Kernel.id_apply]
  have hK : IsMarkovKernel K := ⟨fun x => ⟨by
    rw [hrow, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, hρ]
    exact hab⟩⟩
  have hcomp (μ : Measure X) [IsProbabilityMeasure μ] : K ∘ₘ μ = a • μ + ρ := by
    ext s hs
    have hm : Measurable fun x => (Kernel.id : Kernel X X) x s := Kernel.measurable_coe _ hs
    have hma : Measurable fun x => a * (Kernel.id : Kernel X X) x s :=
      measurable_const.mul hm
    have hid : ∫⁻ x, (Kernel.id : Kernel X X) x s ∂μ = μ s := by
      rw [← Measure.bind_apply hs Kernel.id.aemeasurable, Measure.id_comp]
    rw [Measure.bind_apply hs K.aemeasurable, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    change (∫⁻ x, (a • (Kernel.id : Kernel X X) x + ρ) s ∂μ) = a * μ s + ρ s
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [lintegral_add_left hma (fun _ => ρ s), lintegral_const_mul a hm, hid,
      lintegral_const, measure_univ, mul_one]
  let : IsFiniteMeasure ρ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ⟨K, hK, ?_, ?_, ?_, ?_⟩
  · intro x
    have hx : x ∉ {y | ε < dist y x} := by simp [not_lt.mpr hε.le]
    rw [hrow, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem hx,
      smul_zero, zero_add]
    exact (measure_mono (Set.subset_univ _)).trans_eq hρ
  · intro μ ν _ _
    rw [hcomp μ, hcomp ν]
    simpa only [a, ENNReal.toReal_ofReal (sub_nonneg.mpr hδ₁.le)] using
      tv_smul_add_le μ ν ρ ha
  · intro x y
    rw [hrow, hrow]
    calc
      _ ≤ a.toReal * tv (Measure.dirac x) (Measure.dirac y) :=
        tv_smul_add_le _ _ ρ ha
      _ ≤ 1 - δ := by
        simpa only [a, ENNReal.toReal_ofReal (sub_nonneg.mpr hδ₁.le), mul_one] using
          mul_le_mul_of_nonneg_left (tv_le_one (Measure.dirac x) (Measure.dirac y))
            (sub_nonneg.mpr hδ₁.le)
  · intro hδ₀
    refine ⟨id, measurable_id, ?_, fun x => by simpa using hε.le⟩
    ext x : 1
    rw [hrow, Kernel.deterministic_apply]
    simp [a, ρ, b, hδ₀]
