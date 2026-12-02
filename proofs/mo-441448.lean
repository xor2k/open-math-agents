import OMAStatements.S_mo_441448
import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology

namespace H441448

lemma ball_eq (x ε : ℝ) (hε : 0 < ε) :
    (⋃ n : ℕ, Metric.closedBall x (ε - ε / (n + 1))) = Metric.ball x ε := by
  ext y
  simp only [Set.mem_iUnion, Metric.mem_closedBall, Metric.mem_ball]
  constructor
  · rintro ⟨n, hn⟩
    have : 0 < ε / (n + 1) := by positivity
    linarith
  · intro h
    obtain ⟨n, hn⟩ := exists_nat_gt (ε / (ε - dist y x))
    refine ⟨n, ?_⟩
    have h1 : 0 < ε - dist y x := by linarith
    have h2 : ε / (n + 1) ≤ ε - dist y x := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ h1] at hn
      nlinarith
    linarith

lemma key (ρ ν : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] (x : ℝ) (L : ENNReal)
    (hL : Tendsto (fun r => ρ (Metric.closedBall x r) / ν (Metric.closedBall x r)) (𝓝[>] 0) (𝓝 L))
    (hpos : ∀ ε > 0, 0 < ν (Metric.ball x ε)) :
    Tendsto (fun r => ρ (Metric.ball x r) / ν (Metric.ball x r)) (𝓝[>] 0) (𝓝 L) := by
  rw [(closed_nhds_basis L).tendsto_right_iff]
  rintro K ⟨hKL, hKc⟩
  have hev := hL hKL
  rw [Filter.mem_map, mem_nhdsGT_iff_exists_Ioo_subset] at hev
  obtain ⟨η, hη, hsub⟩ := hev
  filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
  have hε0 : 0 < ε := hε.1
  have hmono : Monotone (fun n : ℕ => Metric.closedBall x (ε - ε / (n + 1))) := by
    intro m n hmn
    apply Metric.closedBall_subset_closedBall
    have : ε / (n + 1) ≤ ε / (m + 1) := by
      apply div_le_div_of_nonneg_left hε0.le (by positivity)
      exact_mod_cast Nat.succ_le_succ hmn
    linarith
  have t1 := tendsto_measure_iUnion_atTop (μ := ρ) hmono
  have t2 := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [ball_eq x ε hε0] at t1 t2
  have t3 : Tendsto (fun n : ℕ => ρ (Metric.closedBall x (ε - ε / (n + 1))) /
      ν (Metric.closedBall x (ε - ε / (n + 1)))) atTop
      (𝓝 (ρ (Metric.ball x ε) / ν (Metric.ball x ε))) :=
    ENNReal.Tendsto.div t1 (Or.inr (hpos ε hε0).ne') t2 (Or.inl (measure_ne_top _ _))
  apply hKc.mem_of_tendsto t3
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply hsub
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have a : 0 < ε / (n + 1) := by positivity
  have b : ε / (n + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  constructor <;> linarith [hε.2]

end H441448

theorem OMA.solution : type_of% @OMA.S_mo_441448.main := by
  intro Ω _ P _ X Y hX hY C hC
  set ν := P.map X
  have hf : Measurable (fun x => condDistrib Y X P x C) := Kernel.measurable_coe _ hC
  set ρ := ν.withDensity (fun x => condDistrib Y X P x C)
  have hρ : ∀ A, MeasurableSet A → ρ A = P (X ⁻¹' A ∩ Y ⁻¹' C) := by
    intro A hA
    rw [withDensity_apply _ hA, setLIntegral_map hA hf hX,
      setLIntegral_preimage_condDistrib hX hY.aemeasurable hC hA]
  have : IsFiniteMeasure ρ := ⟨by rw [hρ _ MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have hν : ∀ A, MeasurableSet A → ν A = P (X ⁻¹' A) := fun A hA => Measure.map_apply hX hA
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ρ ν, Measure.rnDeriv_withDensity ν hf,
    Measure.support_mem_ae (μ := ν)] with x h1 h2 h3
  rw [h2] at h1
  have hpos : ∀ ε > 0, 0 < ν (Metric.ball x ε) := fun ε hε =>
    (Measure.mem_support_iff_forall x).1 h3 _ (Metric.ball_mem_nhds x hε)
  have hk := H441448.key ρ ν x _ h1 hpos
  have hfin : condDistrib Y X P x C ≠ ⊤ := measure_ne_top _ _
  have := (ENNReal.tendsto_toReal hfin).comp hk
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Function.comp, Measure.real, hρ _ Metric.isOpen_ball.measurableSet,
    hν _ Metric.isOpen_ball.measurableSet, ENNReal.toReal_div]
  congr 2
  rw [Set.inter_comm]; rfl
