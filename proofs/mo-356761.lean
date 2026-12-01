import OMAStatements.S_mo_356761

open MeasureTheory
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_356761.main := by
  intro X Y _ _ _ _ _ _ μ _ g _ _ L hL
  classical
  let ρ (x : X) (y : Y) : ℝ := ((g x).rnDeriv μ y).toReal
  have hρ (x : X) : Measurable (ρ x) :=
    ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv (g x) μ)
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  -- The nonnegative terms give a finite infimum at every point.
  let F (n : ℕ) (p : X × Y) : ℝ := ρ (d n) p.2 + (L : ℝ) * dist p.1 (d n)
  let h (p : X × Y) : ℝ := ⨅ n, F n p
  have hF (p : X × Y) : BddBelow (Set.range fun n ↦ F n p) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg L.coe_nonneg dist_nonneg)
  refine ⟨h, ?_, ?_, ?_⟩
  · apply Measurable.iInf
    intro n
    exact ((hρ (d n)).comp measurable_snd).add
      (measurable_const.mul (measurable_fst.dist measurable_const))
  · intro y
    have hle (x x' : X) : h (x, y) - (L : ℝ) * dist x x' ≤ h (x', y) := by
      apply le_ciInf
      intro n
      have hterm : h (x, y) ≤ F n (x, y) := ciInf_le (hF (x, y)) n
      have hdist := mul_le_mul_of_nonneg_left (dist_triangle x x' (d n)) L.coe_nonneg
      dsimp [F] at hterm ⊢
      rw [mul_add] at hdist
      linarith
    apply LipschitzWith.of_dist_le_mul
    intro x x'
    rw [Real.dist_eq]
    have hforward := hle x x'
    have hbackward := hle x' x
    rw [dist_comm x' x] at hbackward
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro x
    have hx : ∀ᵐ y ∂μ, ∀ n : ℕ,
        dist (ρ x y) (ρ (d n) y) ≤ (L : ℝ) * dist x (d n) :=
      ae_all_iff.mpr fun n ↦ hL x (d n)
    filter_upwards [hx] with y hyx
    change h (x, y) = ρ x y
    have hb (n : ℕ) := abs_le.mp (by simpa only [Real.dist_eq] using hyx n :
      |ρ x y - ρ (d n) y| ≤ (L : ℝ) * dist x (d n))
    apply le_antisymm
    · have hlim : h (x, y) ≤ ρ x y + (2 * (L : ℝ)) * dist x x := by
        apply hd.induction_on
          (p := fun z ↦ h (x, y) ≤ ρ x y + (2 * (L : ℝ)) * dist x z) x
        · exact isClosed_le continuous_const (by fun_prop)
        · intro n
          have hterm : h (x, y) ≤ F n (x, y) := ciInf_le (hF (x, y)) n
          dsimp [F] at hterm
          linarith only [hterm, (hb n).1]
      simpa using hlim
    · apply le_ciInf
      intro n
      dsimp [F]
      linarith only [(hb n).2]
