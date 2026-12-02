import OMAStatements.S_mo_429948

open MeasureTheory Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_429948.main := by
  intro q hq
  let r (n i : ℕ) : ℝ := 1 / (2 ^ (i + 2) * ((n : ℝ) + 1))
  let I (n i : ℕ) : Set ℝ := Ioo ((q i : ℝ) - r n i) ((q i : ℝ) + r n i)
  let U (n : ℕ) : Set ℝ := ⋃ i, I n i
  let G : Set ℝ := ⋂ n, U n
  change IsGδ G ∧ volume G = 0 ∧ Dense (G \ range ((↑) : ℚ → ℝ))
  have hOpen (n : ℕ) : IsOpen (U n) := isOpen_iUnion fun _ => isOpen_Ioo
  have hGδ : IsGδ G := IsGδ.iInter_of_isOpen hOpen
  refine ⟨hGδ, ?_, ?_⟩
  · -- Adapted from `vol_S1` in proofs/mo-250714.lean.
    have hLength (n i : ℕ) : volume (I n i) =
        ENNReal.ofReal ((1 / ((n : ℝ) + 1)) / 2 / 2 ^ i) := by
      simp only [I, Real.volume_Ioo]
      congr 1
      dsimp [r]
      rw [pow_add]
      norm_num
      field_simp
      ring
    have hBound (n : ℕ) : volume G ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      calc
        volume G ≤ volume (U n) := measure_mono (iInter_subset U n)
        _ ≤ ∑' i, volume (I n i) := measure_iUnion_le _
        _ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
          simp_rw [hLength n]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
            (summable_geometric_two' _), tsum_geometric_two']
    have hLimit : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
        atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact le_antisymm (ge_of_tendsto' hLimit hBound) zero_le
  · -- Adapted from `main_proof` in proofs/mo-179522.lean.
    have hDense (n : ℕ) : Dense (U n) := by
      refine (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).mono ?_
      rintro x ⟨a, rfl⟩
      obtain ⟨i, rfl⟩ := hq a
      apply mem_iUnion_of_mem i
      change (q i : ℝ) - r n i < (q i : ℝ) ∧ (q i : ℝ) < (q i : ℝ) + r n i
      have hr : 0 < r n i := by dsimp [r]; positivity
      exact ⟨sub_lt_self _ hr, lt_add_of_pos_right _ hr⟩
    have hDenseG : Dense G := dense_iInter_of_isOpen hOpen hDense
    change Dense (G ∩ {x : ℝ | Irrational x})
    exact hDenseG.inter_of_Gδ hGδ IsGδ.setOfPred_irrational dense_irrational
