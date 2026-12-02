import OMAStatements.S_mo_397788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397788.main := by
  intro Ω m0 μ _ ℱ X p hp hp' hX hmem
  constructor
  · rintro ⟨Y, hY, hT⟩
    refine ⟨fun n => (hmem n).1, MeasureTheory.unifIntegrable_of_tendsto_Lp hp hp' hmem hY hT, ?_⟩
    have hev : ∀ᶠ k in Filter.atTop, MeasureTheory.eLpNorm (X k - Y) p μ ≤ 1 :=
      (Filter.Tendsto.eventually_le_const (by norm_num) hT)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    set B : ENNReal := (∑ i ∈ Finset.range N, MeasureTheory.eLpNorm (X i) p μ) + (1 + MeasureTheory.eLpNorm Y p μ)
    have hB : B ≠ ⊤ := by
      refine ENNReal.add_ne_top.2 ⟨?_, ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hY.2.ne⟩⟩
      exact (ENNReal.sum_lt_top.2 fun i _ => (hmem i).2).ne
    refine ⟨B.toNNReal, fun i => ?_⟩
    rw [ENNReal.coe_toNNReal hB]
    rcases lt_or_ge i N with h | h
    · refine le_trans ?_ le_self_add
      exact Finset.single_le_sum (f := fun i => MeasureTheory.eLpNorm (X i) p μ) (fun _ _ => zero_le) (Finset.mem_range.2 h)
    · refine le_trans ?_ le_add_self
      have : X i = (X i - Y) + Y := by abel
      calc MeasureTheory.eLpNorm (X i) p μ = MeasureTheory.eLpNorm ((X i - Y) + Y) p μ := by rw [← this]
        _ ≤ MeasureTheory.eLpNorm (X i - Y) p μ + MeasureTheory.eLpNorm Y p μ :=
          MeasureTheory.eLpNorm_add_le ((hmem i).1.sub hY.1) hY.1 hp
        _ ≤ 1 + MeasureTheory.eLpNorm Y p μ := by gcongr; exact hN i h
  · intro hU
    obtain ⟨C, hC⟩ := hU.2.2
    have h1 : ∀ n, MeasureTheory.eLpNorm (X n) 1 μ ≤ C := fun n =>
      le_trans (MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le hp (hmem n).1) (hC n)
    have hae := hX.ae_tendsto_limitProcess h1
    have hY := hU.memLp_of_ae_tendsto hae
    exact ⟨_, hY, MeasureTheory.tendsto_Lp_finite_of_tendsto_ae hp hp' (fun n => (hmem n).1) hY hU.2.1 hae⟩
