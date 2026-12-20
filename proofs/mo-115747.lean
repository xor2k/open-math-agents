import OMAStatements.S_mo_115747

open MeasureTheory ProbabilityTheory

namespace OMA_Helpers

lemma ae_zero {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : MemLp X 2 μ)
    (h : ∀ s : Set ℝ, MeasurableSet s → μ (X ⁻¹' s) = μ (X ⁻¹' s) * ⊤) :
    X =ᵐ[μ] 0 := by
  have key : ∀ n : ℕ, μ {x | (1 : NNReal) / (n + 1) ≤ ‖X x‖₊} = 0 := by
    intro n
    have hfin := hX.meas_ge_lt_top two_ne_zero (by simp) (ε := 1 / (n + 1)) (by positivity)
    have hm := h {y : ℝ | (1 : NNReal) / (n + 1) ≤ ‖y‖₊}
      (measurableSet_le measurable_const measurable_nnnorm)
    by_contra hne
    exact hfin.ne (hm.trans (ENNReal.mul_top hne))
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_ (measure_iUnion_null key)
  intro x hx
  change X x ≠ 0 at hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (nnnorm_pos.mpr hx)
  exact Set.mem_iUnion.mpr ⟨n, hn.le⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_115747.main := by
  intro Ω _ μ X Y hX hY h
  have hm := h.measure_inter_preimage_eq_mul
  by_cases htop : μ Set.univ = ⊤
  · have hX0 := OMA_Helpers.ae_zero hX (fun s hs => by
      simpa [htop] using hm s Set.univ hs MeasurableSet.univ)
    have hY0 := OMA_Helpers.ae_zero hY (fun s hs => by
      simpa [htop, mul_comm] using hm Set.univ s MeasurableSet.univ hs)
    rw [variance_congr (hX0.add hY0), variance_congr hX0, variance_congr hY0]
    simp
  · have : IsZeroOrProbabilityMeasure μ := by
      refine ⟨?_⟩
      rcases eq_or_ne (μ Set.univ) 0 with hz | hz
      · exact Or.inl hz
      right
      apply (ENNReal.mul_right_inj hz htop).mp
      simpa using (hm Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ).symm
    exact h.variance_add hX hY
