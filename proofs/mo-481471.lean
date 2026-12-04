import OMAStatements.S_mo_481471
open OMA.S_mo_481471
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_481471.main := by
  intro Ω m P hP B F hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    change IsStoppingTime F (fun _ : Ω => ((1 : ℝ≥0) : WithTop ℝ≥0))
    apply isStoppingTime_const
  · intro a t
    exact measurable_const
  · intro a ω
    exact le_rfl
  · intro ω
    exact continuous_const
  · intro ω
    exact continuous_fst
  · intro a
    exact ⟨|a|, fun _ _ => le_rfl⟩
  · have hinc : HasLaw (fun ω => B 1 ω - B 0 ω) (gaussianReal 0 1) P := by
      change HasLaw (B 1 - B 0) (gaussianReal 0 1) P
      simpa using hB.hasLaw_sub 1 0
    have hgauss : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
      first
      | exact measure_singleton _
      | simp [gaussianReal]
    have hne : ∀ᵐ ω ∂P, B 1 ω - B 0 ω ≠ 0 := by
      rw [ae_iff]
      rw [← hinc.map_eq, Measure.map_apply_of_aemeasurable hinc.aemeasurable
        (measurableSet_singleton 0)] at hgauss
      change P {ω | B 1 ω - B 0 ω = 0} = 0 at hgauss
      simpa only [not_not] using hgauss
    have htop : ∀ᵐ ω ∂P, (⨆ a : ℝ, ENNReal.ofReal |terminal B a ω|) = ⊤ := by
      filter_upwards [hne] with ω hω
      apply ENNReal.eq_top_of_forall_nnreal_le
      intro r
      let x : ℝ := B 1 ω - B 0 ω
      calc
        (r : ℝ≥0∞) = ENNReal.ofReal |terminal B ((r : ℝ) / x) ω| := by
          change (r : ℝ≥0∞) = ENNReal.ofReal |(r : ℝ) / x * x|
          rw [div_mul_cancel₀ _ hω, abs_of_nonneg r.coe_nonneg]
          exact ENNReal.ofReal_coe_nnreal.symm
        _ ≤ _ := le_iSup (fun a : ℝ => ENNReal.ofReal |terminal B a ω|) _
    rw [lintegral_congr_ae htop]
    simp
