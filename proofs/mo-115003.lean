import OMAStatements.S_mo_115003

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private theorem geometric_of_minorization {X : Type} [MeasurableSpace X]
    (π ν : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    (K : Kernel X X) [IsMarkovKernel K] (r : ℝ≥0∞) (hr : r ≤ 1)
    (hstationary : K ∘ₘ π = π) (hminor : ∀ x, r • π ≤ K x)
    (n : ℕ) (s : Set X) :
    let d := (1 - r) ^ n
    let mass := ((fun μ : Measure X => K ∘ₘ μ)^[n] ν) s
    mass ≤ π s + d ∧ π s ≤ mass + d := by
  have hstep (μ : Measure X) : (μ Set.univ * r) • π ≤ K ∘ₘ μ := by
    rw [Measure.le_iff]
    intro t ht
    rw [Measure.smul_apply, smul_eq_mul, Measure.bind_apply ht K.aemeasurable]
    calc
      (μ Set.univ * r) * π t = ∫⁻ _ : X, r * π t ∂μ := by
        rw [lintegral_const]
        ac_rfl
      _ ≤ _ := lintegral_mono fun x => by
        simpa only [Measure.smul_apply, smul_eq_mul] using hminor x t

  -- The iterate contains a stationary component and a remainder of mass `(1 - r)^n`.
  have hdecomp (m : ℕ) : ∃ (c : ℝ≥0∞) (ρ : Measure X),
      ((fun μ : Measure X => K ∘ₘ μ)^[m] ν) = c • π + ρ ∧
      ρ Set.univ = (1 - r) ^ m ∧ c + (1 - r) ^ m = 1 := by
    induction m with
    | zero => exact ⟨0, ν, by simp, by simp, by simp⟩
    | succ m ih =>
        obtain ⟨c, ρ, hiter, hρ, hc⟩ := ih
        let a := ρ Set.univ * r
        have hle : a • π ≤ K ∘ₘ ρ := hstep ρ
        have hd : (1 - r) ^ m ≠ ∞ := (ENNReal.add_ne_top.mp (hc.trans_ne ENNReal.one_ne_top)).2
        have : IsFiniteMeasure (a • π) :=
          ⟨by simpa only [a, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, hρ] using
            ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hd) (hr.trans_lt ENNReal.one_lt_top)⟩
        refine ⟨c + a, K ∘ₘ ρ - a • π, ?_, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', hiter, Measure.comp_add, Measure.comp_smul, hstationary,
            add_smul, add_assoc, add_comm (a • π), Measure.sub_add_cancel_of_le hle]
        · rw [Measure.sub_apply MeasurableSet.univ hle, Measure.comp_apply_univ,
            Measure.smul_apply, smul_eq_mul, measure_univ (μ := π), mul_one]
          dsimp only [a]
          rw [hρ]
          rw [pow_succ, ENNReal.mul_sub (fun _ _ => hd), mul_one]
        · dsimp only [a]
          rw [hρ, pow_succ, add_assoc, ← mul_add, add_comm r, tsub_add_cancel_of_le hr, mul_one, hc]

  dsimp only
  obtain ⟨c, ρ, hiter, hρ, hc⟩ := hdecomp n
  rw [hiter, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have hρs : ρ s ≤ (1 - r) ^ n := (measure_mono (Set.subset_univ s)).trans_eq hρ
  have hc₁ : c ≤ 1 := (le_self_add (a := c) (b := (1 - r) ^ n)).trans_eq hc
  constructor
  · calc
      c * π s + ρ s ≤ 1 * π s + (1 - r) ^ n := by gcongr
      _ = _ := by rw [one_mul]
  · calc
      π s = (c + (1 - r) ^ n) * π s := by rw [hc, one_mul]
      _ = c * π s + (1 - r) ^ n * π s := add_mul _ _ _
      _ ≤ c * π s + (1 - r) ^ n * 1 := by gcongr; exact prob_le_one
      _ ≤ _ := by simp

theorem OMA.solution : type_of% @OMA.S_mo_115003.main := by
  intro X mX base p q π ν hπ hν K hK r _ hr hp hq hπ_density hπ_stationary hK_density n s _
  have hminor (x : X) : (r : ℝ≥0∞) • π ≤ K x := by
    -- adapted from `accept_law` in mo-427647.lean
    rw [hπ_density, ← withDensity_smul' _ _ ENNReal.coe_ne_top]
    refine (withDensity_mono (Filter.Eventually.of_forall fun y => ?_)).trans (hK_density x)
    change (r : ℝ≥0∞) * (p y : ℝ≥0∞) ≤ OMA.S_mo_115003.acceptedDensity p q x y
    rw [OMA.S_mo_115003.acceptedDensity, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    refine le_min (hq y) ?_
    apply (le_div_iff₀ (hp x)).2
    calc
      r * p y * p x = p y * (r * p x) := by ac_rfl
      _ ≤ p y * q x := by gcongr; exact hq x
  exact geometric_of_minorization π ν K r (ENNReal.coe_le_one_iff.mpr hr.le)
    hπ_stationary hminor n s
