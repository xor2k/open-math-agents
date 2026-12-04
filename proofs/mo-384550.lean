import OMAStatements.S_mo_384550

open OMA.S_mo_384550
open MeasureTheory
open scoped ENNReal

lemma omaW1_comm {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (μ ν : Measure E) : W1 μ ν = W1 ν μ := by
  unfold W1
  congr 1
  funext f
  rw [abs_sub_comm]

lemma omaW1_triangle {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (μ ν ρ : Measure E) : W1 μ ρ ≤ W1 μ ν + W1 ν ρ := by
  unfold W1
  refine iSup_le fun f => ?_
  calc
    ENNReal.ofReal |(∫ x, f.val x ∂μ) - (∫ x, f.val x ∂ρ)| ≤
        ENNReal.ofReal (|(∫ x, f.val x ∂μ) - (∫ x, f.val x ∂ν)| +
          |(∫ x, f.val x ∂ν) - (∫ x, f.val x ∂ρ)|) :=
      ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ = ENNReal.ofReal |(∫ x, f.val x ∂μ) - (∫ x, f.val x ∂ν)| +
        ENNReal.ofReal |(∫ x, f.val x ∂ν) - (∫ x, f.val x ∂ρ)| :=
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add
      (le_iSup (fun g : {g : E → ℝ // LipschitzWith 1 g} =>
        ENNReal.ofReal |(∫ x, g.val x ∂μ) - (∫ x, g.val x ∂ν)|) f)
      (le_iSup (fun g : {g : E → ℝ // LipschitzWith 1 g} =>
        ENNReal.ofReal |(∫ x, g.val x ∂ν) - (∫ x, g.val x ∂ρ)|) f)

lemma omaW1_four {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (μ ν ρ σ : Measure E) (a b : ℝ≥0∞)
    (hμ : W1 μ ρ ≤ a) (hν : W1 ν σ ≤ b) :
    W1 μ ν ≤ W1 ρ σ + (a + b) := by
  calc
    W1 μ ν ≤ W1 μ ρ + W1 ρ ν := omaW1_triangle μ ρ ν
    _ ≤ a + (W1 ρ σ + b) := by
      apply add_le_add hμ
      calc
        W1 ρ ν ≤ W1 ρ σ + W1 σ ν := omaW1_triangle ρ σ ν
        _ ≤ W1 ρ σ + b := by
          rw [omaW1_comm σ ν]
          exact add_le_add le_rfl hν
    _ = W1 ρ σ + (a + b) := by ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_384550.main := by
  intro E Ω _ _ _ _ _ _ P _ μ ν x₀ hμ hν n m hn hm X Y hX hY a b
  let A : Set Ω := {ω | W1 μ.toMeasure (empirical (X ω)) > a}
  let B : Set Ω := {ω | W1 ν.toMeasure (empirical (Y ω)) > b}
  change _ ≤ P A + P B
  refine le_trans (measure_mono ?_) (measure_union_le A B)
  intro ω hω
  let ρ := empirical (X ω)
  let σ := empirical (Y ω)
  change W1 μ.toMeasure ν.toMeasure > W1 ρ σ + (a + b) ∨
    W1 ρ σ > W1 μ.toMeasure ν.toMeasure + (a + b) at hω
  change W1 μ.toMeasure ρ > a ∨ W1 ν.toMeasure σ > b
  by_contra h
  have hρ : W1 μ.toMeasure ρ ≤ a := le_of_not_gt (fun h' => h (Or.inl h'))
  have hσ : W1 ν.toMeasure σ ≤ b := le_of_not_gt (fun h' => h (Or.inr h'))
  rcases hω with hω | hω
  · exact (not_lt_of_ge (omaW1_four _ _ _ _ a b hρ hσ)) hω
  · rw [omaW1_comm μ.toMeasure ρ] at hρ
    rw [omaW1_comm ν.toMeasure σ] at hσ
    exact (not_lt_of_ge (omaW1_four _ _ _ _ a b hρ hσ)) hω
