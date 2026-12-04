import OMAStatements.S_mo_381854
open OMA.S_mo_381854
open MeasureTheory ProbabilityTheory Set Filter

noncomputable def spike381854 (t : Fin 1 → ℝ) (ω : ℝ) : ℝ :=
  if t 0 = ω then 1 else 0

noncomputable def prob381854 : Measure ℝ := volume.restrict (Icc 0 1)

lemma prob381854_univ : prob381854 univ = 1 := by
  simp [prob381854, Real.volume_Icc]

lemma spike381854_ae (t : Fin 1 → ℝ) :
    spike381854 t =ᵐ[prob381854] (fun _ => 0) := by
  have hn : prob381854 ({t 0} : Set ℝ) = 0 := by
    apply le_antisymm _ zero_le
    calc
      prob381854 ({t 0} : Set ℝ) ≤ volume ({t 0} : Set ℝ) :=
        Measure.restrict_le_self _
      _ = 0 := measure_singleton _
  have hne : ∀ᵐ ω ∂prob381854, ω ≠ t 0 := by
    rw [ae_iff]
    simpa using hn
  filter_upwards [hne] with ω hω
  simp [spike381854, Ne.symm hω]

lemma spike381854_measurable (t : Fin 1 → ℝ) : Measurable (spike381854 t) := by
  unfold spike381854
  apply Measurable.ite _ measurable_const measurable_const
  change MeasurableSet {ω : ℝ | t 0 = ω}
  simpa only [eq_comm] using (show MeasurableSet {ω : ℝ | ω = t 0} from
    measurableSet_singleton (t 0))

lemma spike381854_not_continuous (ω : ℝ) :
    ¬ Continuous (fun t => spike381854 t ω) := by
  intro h
  have hc : Continuous (fun x : ℝ => spike381854 (fun _ => x) ω) :=
    h.comp (continuous_pi (fun _ => continuous_id))
  have ho := hc.isOpen_preimage (Ioi (1 / 2)) isOpen_Ioi
  have he : (fun x : ℝ => spike381854 (fun _ => x) ω) ⁻¹' Ioi (1 / 2) = {ω} := by
    ext x
    by_cases hx : x = ω <;> norm_num [spike381854, hx]
  rw [he] at ho
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho ω (mem_singleton ω)
  have hmem : ω + ε / 2 ∈ Metric.ball ω ε := by
    rw [Metric.mem_ball, Real.dist_eq, show ω + ε / 2 - ω = ε / 2 by ring,
      abs_of_pos (by positivity)]
    linarith
  have heq : ω + ε / 2 = ω := hb hmem
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381854.main) := by
  intro h
  let : IsProbabilityMeasure prob381854 := ⟨prob381854_univ⟩
  have hm := (h 1 ℝ prob381854 spike381854 spike381854_measurable (by
    constructor
    intro s
    have hz : (fun ω => s.restrict (fun x => spike381854 x ω)) =ᵐ[prob381854]
        (fun _ => (0 : s → ℝ)) := by
      have hcoord : ∀ᵐ ω ∂prob381854, ∀ t : s, spike381854 t ω = 0 :=
        ae_all_iff.mpr (fun t => spike381854_ae t)
      filter_upwards [hcoord] with ω hω
      funext t
      exact hω t
    have hconst : HasGaussianLaw (fun _ : ℝ => (0 : s → ℝ)) prob381854 := by
      constructor
      simpa [Measure.map_const] using
        (inferInstance : IsGaussian (Measure.dirac (0 : s → ℝ)))
    exact hconst.congr hz.symm)).2
    ⟨fun _ _ => 0, fun _ => measurable_const, spike381854_ae,
      ae_of_all _ (fun _ => continuous_const)⟩
  have hf : ∀ᵐ ω ∂prob381854, False := by
    filter_upwards [hm] with ω hω
    exact spike381854_not_continuous ω hω
  have hz : prob381854 = 0 := by simpa using hf
  simpa [hz] using prob381854_univ
