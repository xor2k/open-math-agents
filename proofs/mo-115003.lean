import OMAStatements.S_mo_115003

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_115003.main := by
  intro X _ base p q π ν _ _ K _ r _ hr hp hpq hπ hstat hK
  let c : ℝ≥0∞ := r
  let d : ℝ≥0∞ := 1 - c
  have hc : c ≤ 1 := by
    change (r : ℝ≥0∞) ≤ 1
    exact_mod_cast hr.le
  have hcd : c + d = 1 := by
    simpa [d, add_comm] using tsub_add_cancel_of_le hc
  have hminor (x : X) : c • π ≤ K x := by
    rw [hπ, ← withDensity_smul' c _ ENNReal.coe_ne_top]
    refine (withDensity_mono (ae_of_all _ ?_)).trans (hK x)
    intro y
    change (r : ℝ≥0∞) * (p y : ℝ≥0∞) ≤
      (↑(min (q y) (p y * q x / p x)) : ℝ≥0∞)
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
    refine le_min (hpq y) ((le_div_iff₀ (hp x)).2 ?_)
    calc
      r * p y * p x = p y * (r * p x) := by ac_rfl
      _ ≤ p y * q x := by gcongr; exact hpq x
  have hpush (μ : Measure X) : (μ Set.univ * c) • π ≤ K ∘ₘ μ := by
    refine Measure.le_iff.2 fun s hs => ?_
    change ((μ Set.univ * c) • π) s ≤ (Measure.bind μ K) s
    rw [Measure.smul_apply, smul_eq_mul, Measure.bind_apply hs K.aemeasurable]
    calc
      _ = ∫⁻ _ : X, c * π s ∂μ := by rw [lintegral_const]; ac_rfl
      _ ≤ _ := lintegral_mono fun x => by
        simpa only [Measure.smul_apply, smul_eq_mul] using hminor x s
  have hiter (n : ℕ) :
      ∃ (a : ℝ≥0∞) (ρ : Measure X),
        ((fun μ : Measure X => K ∘ₘ μ)^[n] ν) = a • π + ρ ∧
        ρ Set.univ = d ^ n ∧ a + d ^ n = 1 := by
    induction n with
    | zero =>
        exact ⟨0, ν, by simp, by simp, by simp⟩
    | succ n ih =>
        obtain ⟨a, ρ, hμ, hρ, ha⟩ := ih
        have hle : (d ^ n * c) • π ≤ K ∘ₘ ρ := by
          simpa only [hρ] using hpush ρ
        have hd : d ^ n ≤ 1 := ha ▸ le_add_self
        have hfinite : d ^ n * c ≠ ⊤ := by
          apply ne_of_lt
          calc
            d ^ n * c ≤ d ^ n * 1 := by gcongr
            _ ≤ 1 := by simpa using hd
            _ < ⊤ := ENNReal.one_lt_top
        letI : IsFiniteMeasure ((d ^ n * c) • π) := π.smul_finite hfinite
        let ρ' := K ∘ₘ ρ - (d ^ n * c) • π
        have hdecomp : (d ^ n * c) • π + ρ' = K ∘ₘ ρ := by
          rw [add_comm]
          exact Measure.sub_add_cancel_of_le hle
        have hsplit : d ^ n * c + d ^ (n + 1) = d ^ n := by
          rw [pow_succ, ← mul_add, hcd, mul_one]
        refine ⟨a + d ^ n * c, ρ', ?_, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', hμ, Measure.comp_add, Measure.comp_smul,
            hstat, add_smul, add_assoc, hdecomp]
        · apply (ENNReal.add_right_inj hfinite).mp
          calc
            d ^ n * c + ρ' Set.univ = (K ∘ₘ ρ) Set.univ := by
              simpa [Measure.add_apply, Measure.smul_apply, smul_eq_mul] using
                congrArg (fun μ : Measure X => μ Set.univ) hdecomp
            _ = d ^ n := (Measure.comp_apply_univ).trans hρ
            _ = d ^ n * c + d ^ (n + 1) := hsplit.symm
        · rw [add_assoc, hsplit, ha]
  intro n s _hs
  change ((fun μ : Measure X => K ∘ₘ μ)^[n] ν) s ≤ π s + d ^ n ∧
    π s ≤ ((fun μ : Measure X => K ∘ₘ μ)^[n] ν) s + d ^ n
  obtain ⟨a, ρ, hμ, hρ, ha⟩ := hiter n
  have ha' : a ≤ 1 := ha ▸ le_self_add
  have hπs : π s ≤ 1 := (measure_mono (Set.subset_univ s)).trans measure_univ.le
  rw [hμ, Measure.add_apply _ _ s, Measure.smul_apply, smul_eq_mul]
  constructor
  · have h₁ : a * π s ≤ π s := by
      calc
        a * π s ≤ 1 * π s := by gcongr
        _ = π s := one_mul _
    have h₂ : ρ s ≤ d ^ n := hρ ▸ measure_mono (Set.subset_univ s)
    exact add_le_add h₁ h₂
  · calc
      π s = (a + d ^ n) * π s := by rw [ha, one_mul]
      _ = a * π s + d ^ n * π s := add_mul _ _ _
      _ ≤ (a * π s + ρ s) + d ^ n := by
        have h₁ : a * π s ≤ a * π s + ρ s := le_self_add
        have h₂ : d ^ n * π s ≤ d ^ n := by
          calc
            d ^ n * π s ≤ d ^ n * 1 := by gcongr
            _ = d ^ n := mul_one _
        exact add_le_add h₁ h₂
