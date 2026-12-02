import OMAStatements.S_mo_298375

open MeasureTheory ProbabilityTheory Set ComplexConjugate
open OMA.S_mo_298375

namespace OMA.Mo298375

private abbrev Time := Set.Icc (0 : ℝ) 1
private abbrev Path := C(Time, Fin 2 → ℝ)

local instance (E : Type) [TopologicalSpace E] : BorelSpace C(Time, E) := ⟨rfl⟩

private def coordinates (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

private theorem continuous_coordinates : Continuous coordinates := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [coordinates] <;> fun_prop

/-- An affine path whose velocity is the initial position turned by a right angle
and multiplied by a sign. -/
private noncomputable def trajectory (s : ℝ) (z : ℂ) : Path :=
  ⟨fun t => coordinates (z + (↑(s * (t : ℝ)) : ℂ) * (Complex.I * z)),
    continuous_coordinates.comp (by fun_prop)⟩

private theorem continuous_trajectory (s : ℝ) : Continuous (trajectory s) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℂ × Time =>
    coordinates (p.1 + (↑(s * (p.2 : ℝ)) : ℂ) * (Complex.I * p.1)))
  exact continuous_coordinates.comp (by fun_prop)

private theorem measurable_trajectory (s : ℝ) : Measurable (trajectory s) :=
  (continuous_trajectory s).measurable

private theorem projected_value (l : Fin 2 → ℝ) (s : ℝ) (z : ℂ) (t : Time) :
    proj l (trajectory s z) t =
      ((⟨l 0, -l 1⟩ : ℂ) * (z + (↑(s * (t : ℝ)) : ℂ) * (Complex.I * z))).re := by
  simp only [proj, trajectory, ContinuousMap.coe_mk]
  rw [Fin.sum_univ_two, Complex.mul_re]
  simp [coordinates]

/-- Reflection across the line on which multiplication by c is real. -/
private noncomputable def reflect (c : ℂ) (hc : c ≠ 0) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  Complex.conjLIE.trans (_root_.rotation ⟨conj c / c, by
    change conj c / c ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hc)]⟩)

private theorem mul_reflect (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    c * reflect c hc z = conj (c * z) := by
  change c * ((conj c / c) * conj z) = conj (c * z)
  rw [map_mul]
  field_simp

private theorem proj_trajectory_reflect (l : Fin 2 → ℝ) (c : ℂ)
    (hc : c ≠ 0) (hl : c = ⟨l 0, -l 1⟩) (z : ℂ) :
    proj l (trajectory (-1) (reflect c hc z)) = proj l (trajectory 1 z) := by
  ext t
  rw [projected_value, projected_value, ← hl]
  have h : c * (reflect c hc z + (↑((-1 : ℝ) * (t : ℝ)) : ℂ) *
      (Complex.I * reflect c hc z)) =
      conj (c * (z + (↑((1 : ℝ) * (t : ℝ)) : ℂ) * (Complex.I * z))) := by
    simp only [one_mul, neg_one_mul, Complex.ofReal_neg]
    calc
      _ = c * reflect c hc z + (-(↑(t : ℝ) : ℂ)) * Complex.I * (c * reflect c hc z) := by
        ring
      _ = _ := by
        rw [mul_reflect]
        simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
        ring
  rw [h, Complex.conj_re]

private def disk : Set ℂ := Metric.ball 0 1 \ {0}

private theorem measurableSet_disk : MeasurableSet disk :=
  Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton 0)

private theorem volume_disk_ne_zero : volume disk ≠ 0 := by
  rw [disk, measure_sdiff_null (measure_singleton (0 : ℂ))]
  exact (Metric.measure_ball_pos volume 0 zero_lt_one).ne'

private theorem volume_disk_ne_top : volume disk ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top).ne

private noncomputable def diskLaw : Measure ℂ := ProbabilityTheory.cond volume disk

private theorem diskLaw_probability : IsProbabilityMeasure diskLaw := by
  constructor
  rw [diskLaw, cond_apply measurableSet_disk, Set.inter_univ,
    ENNReal.inv_mul_cancel volume_disk_ne_zero volume_disk_ne_top]

private theorem diskLaw_map (f : ℂ ≃ₗᵢ[ℝ] ℂ) : diskLaw.map f = diskLaw := by
  have hf : f ⁻¹' disk = disk := by
    ext z
    simp [disk]
  have h := f.measurePreserving.restrict_preimage measurableSet_disk
  rw [hf] at h
  rw [diskLaw, ProbabilityTheory.cond, Measure.map_smul, h.map_eq]

private theorem measurable_projected (l : Fin 2 → ℝ) (s : ℝ) :
    Measurable (fun z => proj l (trajectory s z)) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℂ × Time => proj l (trajectory s p.1) p.2)
  simp_rw [projected_value]
  fun_prop

private theorem projected_identDistrib (l : Fin 2 → ℝ) :
    IdentDistrib (fun z => proj l (trajectory 1 z))
      (fun z => proj l (trajectory (-1) z)) diskLaw diskLaw := by
  refine ⟨(measurable_projected l 1).aemeasurable, (measurable_projected l (-1)).aemeasurable, ?_⟩
  let c : ℂ := ⟨l 0, -l 1⟩
  by_cases hc : c = 0
  · have h (z : ℂ) : proj l (trajectory 1 z) = proj l (trajectory (-1) z) := by
      ext t
      rw [projected_value, projected_value]
      change (c * _).re = (c * _).re
      simp [hc]
    exact congrArg (fun f : ℂ → C(Time, ℝ) => Measure.map f diskLaw) (funext h)
  · let f := reflect c hc
    have h : (fun z => proj l (trajectory 1 z)) =
        (fun z => proj l (trajectory (-1) z)) ∘ f :=
      funext fun z => (proj_trajectory_reflect l c hc rfl z).symm
    rw [h, ← Measure.map_map (measurable_projected l (-1)) f.continuous.measurable,
      diskLaw_map f]

private def t₀ : Time := ⟨0, by norm_num⟩
private def t₁ : Time := ⟨1, by norm_num⟩

private def endpointDet (x : Path) : ℝ :=
  x t₀ 0 * x t₁ 1 - x t₀ 1 * x t₁ 0

private theorem continuous_endpointDet : Continuous endpointDet := by
  unfold endpointDet
  fun_prop

private theorem endpointDet_trajectory (s : ℝ) (z : ℂ) :
    endpointDet (trajectory s z) = s * (z.re ^ 2 + z.im ^ 2) := by
  simp [endpointDet, coordinates, trajectory, t₀, t₁, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im]
  ring

private theorem different_laws :
    ¬ IdentDistrib (trajectory 1) (trajectory (-1)) diskLaw diskLaw := by
  intro h
  let A : Set Path := {x | 0 < endpointDet x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const continuous_endpointDet.measurable
  have hm := congrArg (fun μ : Measure Path => μ A) h.map_eq
  change (Measure.map (trajectory 1) diskLaw) A =
    (Measure.map (trajectory (-1)) diskLaw) A at hm
  rw [Measure.map_apply (measurable_trajectory 1) hA,
    Measure.map_apply (measurable_trajectory (-1)) hA] at hm
  have hpos : disk ⊆ trajectory 1 ⁻¹' A := by
    intro z hz
    have hn : z ≠ 0 := by simpa using hz.2
    change 0 < endpointDet (trajectory 1 z)
    rw [endpointDet_trajectory, one_mul]
    by_contra! hle
    apply hn
    apply Complex.ext <;> simp <;> nlinarith
  have hneg : trajectory (-1) ⁻¹' A = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z
    change ¬ 0 < endpointDet (trajectory (-1) z)
    rw [endpointDet_trajectory]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  rw [hneg, measure_empty] at hm
  have hzero := measure_mono (μ := diskLaw) hpos
  rw [hm, diskLaw, cond_apply_self volume_disk_ne_zero volume_disk_ne_top] at hzero
  exact one_ne_zero (nonpos_iff_eq_zero.mp hzero)

end OMA.Mo298375

open OMA.Mo298375 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298375.main) := by
  intro h
  exact different_laws (h 2 le_rfl ℂ ℂ diskLaw diskLaw diskLaw_probability diskLaw_probability
    (trajectory 1) (trajectory (-1)) (measurable_trajectory 1)
    (measurable_trajectory (-1)) projected_identDistrib)
