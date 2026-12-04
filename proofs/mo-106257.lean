import OMAStatements.S_mo_106257
open OMA.S_mo_106257
open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_106257.main := by
  classical
  intro Ω _ μ _ n X A hA _ m q hm hq hstep
  let S (k : ℕ) : Set Ω := {ω | ∀ j < k * m, X j ω ∉ A}
  let F (k : ℕ) : Ω → ℝ≥0∞ := (S k).indicator (fun _ => (m : ℝ≥0∞))
  have hS (k : ℕ) : MeasurableSet (S k) := by
    have heq : S k = ⋂ j : ℕ, ⋂ _ : j < k * m, ({ω | X j ω ∈ A} : Set Ω)ᶜ := by
      ext ω
      simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hA j).compl
  have hF (k : ℕ) : Measurable (F k) :=
    measurable_const.indicator (hS k)
  have hprob (k : ℕ) : μ (S k) ≤ q ^ k := by
    induction k with
    | zero =>
      simpa using (measure_mono (Set.subset_univ (S 0)) :
        μ (S 0) ≤ μ Set.univ)
    | succ k ih =>
      calc
        μ (S (k + 1)) ≤ q * μ (S k) := hstep k
        _ ≤ q * q ^ k := by gcongr
        _ = q ^ (k + 1) := by rw [pow_succ']
  have hsum (ω : Ω) (K : ℕ) (hK : ∀ k < K, ω ∈ S k) :
      ((K * m : ℕ) : ℝ≥0∞) ≤ ∑' k, F k ω := by
    calc
      ((K * m : ℕ) : ℝ≥0∞) = ∑ k ∈ Finset.range K, F k ω := by
        symm
        calc
          ∑ k ∈ Finset.range K, F k ω =
              ∑ _k ∈ Finset.range K, (m : ℝ≥0∞) := by
                apply Finset.sum_congr rfl
                intro k hk
                exact Set.indicator_of_mem (hK k (Finset.mem_range.mp hk)) _
          _ = ((K * m : ℕ) : ℝ≥0∞) := by simp
      _ ≤ ∑' k, F k ω := by
        first | exact ENNReal.sum_le_tsum _ | exact?
  have hpoint (ω : Ω) :
      sInf {r : ℝ≥0∞ | ∃ j : ℕ, r = (j : ℝ≥0∞) ∧ X j ω ∈ A} ≤
        ∑' k, F k ω := by
    by_cases h : ∃ K : ℕ, ∃ j < K * m, X j ω ∈ A
    · obtain ⟨j, hj, hjA⟩ := Nat.find_spec h
      refine le_trans (b := (j : ℝ≥0∞)) (sInf_le ?_) (le_trans ?_ (hsum ω (Nat.find h) ?_))
      · exact ⟨j, rfl, hjA⟩
      · exact_mod_cast hj.le
      · intro k hk j hjk hjA'
        exact (Nat.find_min h hk) ⟨j, hjk, hjA'⟩
    · have htop : (⊤ : ℝ≥0∞) ≤ ∑' k, F k ω := by
        have hcast : ∀ K : ℕ, (K : ℝ≥0∞) ≤ ∑' k, F k ω := by
          intro K
          refine le_trans ?_ (hsum ω K ?_)
          · exact_mod_cast (show K ≤ K * m by
              simpa using Nat.mul_le_mul_left K (show 1 ≤ m from hm))
          · intro k _ j hj hjA
            exact h ⟨k, j, hj, hjA⟩
        have ht : (⨆ K : ℕ, (K : ℝ≥0∞)) = ⊤ := by
          first | exact ENNReal.iSup_natCast | exact?
        rw [← ht]
        exact iSup_le hcast
      exact le_top.trans htop
  calc
    _ ≤ ∫⁻ ω, (∑' k, F k ω) ∂μ := lintegral_mono hpoint
    _ = ∑' k, ∫⁻ ω, F k ω ∂μ := by
      first | exact lintegral_tsum hF | exact lintegral_tsum (fun k => (hF k).aemeasurable)
    _ ≤ ∑' k : ℕ, (m : ℝ≥0∞) * q ^ k := by
      apply ENNReal.tsum_le_tsum
      intro k
      have hi : (∫⁻ ω, F k ω ∂μ) = (m : ℝ≥0∞) * μ (S k) := by
        first
        | exact lintegral_indicator_const (hS k) _
        | simp [F, lintegral_indicator, hS, lintegral_const, Measure.restrict_apply]
      rw [hi]
      gcongr
      exact hprob k
    _ = (m : ℝ≥0∞) * (1 - q)⁻¹ := by
      first
      | rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      | rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric hq]
      | rw [← ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      | rw [← ENNReal.tsum_mul_left, ENNReal.tsum_geometric hq]
