import OMAStatements.S_mo_490288

open MeasureTheory Set Filter Topology
open OMA.S_mo_490288 (Path)
open scoped ENNReal

/-- Prokhorov compactness gives a weakly convergent subsequence of the weighted
probability measures. Undoing the weight transfers the convergence to the original measures. -/
theorem OMA.solution : type_of% @OMA.S_mo_490288.main := by
  intro d
  let mPath : MeasurableSpace (Path d) := borel _
  have : BorelSpace (Path d) := ⟨rfl⟩
  dsimp only
  intro μ w hw hprob htight
  let ν : ℕ → ProbabilityMeasure (Path d) :=
    fun n => ⟨(μ n).withDensity (fun x => ENNReal.ofReal (w x)), hprob n⟩
  -- adapted from `G54.exists_coupling_of_tendsto` in proofs/Green54.green_54.lean
  have hcompact : IsCompact (closure (range ν)) := by
    apply isCompact_closure_of_isTightMeasureSet
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, htail⟩ := htight ε hε
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact htail n
  obtain ⟨p, _, φ, hφ, hlim⟩ :=
    hcompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  let q : Path d → ℝ≥0∞ := fun x => ENNReal.ofReal ((w x)⁻¹)
  have hq : Measurable q :=
    (w.continuous.inv₀ (fun x => (hw x).ne')).measurable.ennreal_ofReal
  refine ⟨(p : Measure _).withDensity q, φ, ?_, hφ, ?_⟩
  · exact SigmaFinite.withDensity_of_ne_top' (fun _ => ENNReal.ofReal_ne_top)
  intro f hf
  have hc : Continuous (fun x => f x / w x) :=
    f.continuous.div w.continuous (fun x => (hw x).ne')
  obtain ⟨g, hg⟩ : ∃ g : BoundedContinuousFunction (Path d) ℝ,
      ∀ x, g x = f x / w x := by
    rcases hf with hf | ⟨C, hC⟩
    · have hs : HasCompactSupport (fun x => f x / w x) := by
        simp only [div_eq_mul_inv]
        change HasCompactSupport ((f : Path d → ℝ) * (fun x => (w x)⁻¹))
        exact hf.mul_right
      exact ⟨ofCompactSupport _ hc hs, fun _ => rfl⟩
    · exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc C hC, fun _ => rfl⟩
  have hintegral (m : Measure (Path d)) :
      (∫ x, f x ∂m.withDensity q) = ∫ x, g x ∂m := by
    rw [integral_withDensity_eq_integral_toReal_smul hq
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) (fun x => f x)]
    apply integral_congr_ae
    refine ae_of_all _ (fun x => ?_)
    rw [hg, div_eq_inv_mul]
    simp [q, ENNReal.toReal_ofReal (inv_nonneg.mpr (hw x).le), smul_eq_mul]
  have hcancel (n : ℕ) : (ν n : Measure _).withDensity q = μ n := by
    have hq_eq : q = fun x => (ENNReal.ofReal (w x))⁻¹ :=
      funext (fun x => ENNReal.ofReal_inv_of_pos (hw x))
    rw [hq_eq]
    exact withDensity_inv_same w.continuous.measurable.ennreal_ofReal
      (ae_of_all _ (fun x => (ENNReal.ofReal_pos.mpr (hw x)).ne'))
      (ae_of_all _ (fun _ => ENNReal.ofReal_ne_top))
  have hweak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim g
  simp_rw [Function.comp_apply, ← hintegral, hcancel] at hweak
  exact hweak
