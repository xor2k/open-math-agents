import OMAStatements.S_mo_410318

open OMA.S_mo_410318
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_410318.main := by
  let F : ℝ → (Bool × ℕ → ℝ) := fun z _ => z
  have hF : Measurable F := measurable_pi_lambda _ (fun _ => measurable_id)
  let μ : Measure (Bool × ℕ → ℝ) := Measure.map F (gaussianReal 0 1)
  have hμ : IsProbabilityMeasure μ := by
    constructor
    change Measure.map F (gaussianReal 0 1) Set.univ = 1
    rw [Measure.map_apply hF MeasurableSet.univ, Set.preimage_univ, measure_univ]
  let c : Bool → ℕ → ℝ≥0 := fun a i => (i : ℝ≥0) + (if a then 2 else 1)
  have hc : ∀ a i, 0 < c a i := by
    intro a i
    cases a <;> dsimp [c] <;> positivity
  have hcm : ∀ a, StrictMono (c a) := by
    intro a i j hij
    change (i : ℝ≥0) + _ < (j : ℝ≥0) + _
    exact add_lt_add_left (show (i : ℝ≥0) < (j : ℝ≥0) by exact_mod_cast hij) _
  let d : Bool → (Bool × ℕ → ℝ) → ℕ → ℝ :=
    fun a x i => (c a i : ℝ) * x (a, i)
  have hd : ∀ a i, Measurable (fun x => d a x i) :=
    fun a i => measurable_const.mul (measurable_pi_apply (a, i))
  refine ⟨fun _ => μ, d, fun a i => c a i ^ 2, fun _ => hμ, hd, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · intro a i
    exact pow_pos (hc a i) _
  · intro a i j hij
    exact pow_lt_pow_left₀ (hcm a hij) zero_le (by decide)
  · intro i he
    have hh : c false i < c true i := by
      change (i : ℝ≥0) + 1 < (i : ℝ≥0) + 2
      exact add_lt_add_right (show (1 : ℝ≥0) < 2 by norm_num) _
    exact (ne_of_lt (pow_lt_pow_left₀ hh zero_le (by decide : (2 : ℕ) ≠ 0))) he
  · intro a i
    change Measure.map (fun x => d a x i) (Measure.map F (gaussianReal 0 1)) = _
    rw [Measure.map_map (hd a i) hF]
    change Measure.map (fun z : ℝ => (c a i : ℝ) * z) (gaussianReal 0 1) = _
    first
    | rw [gaussianReal_map_const_mul]
      simp
    | rw [gaussianReal_map_mul_left]
      simp
    | rw [gaussianReal_map_mul]
      simp
    congr 1
  · intro T hT
    let s : Set (Bool × ℕ → ℝ) := {x | T x ≠ false}
    have hs : MeasurableSet s := (hT (measurableSet_singleton false)).compl
    have hst : {x | T x ≠ true} = sᶜ := by
      ext x
      cases T x <;> simp [s]
    by_cases h : (1 / 2 : ℝ≥0∞) ≤ μ s
    · exact ⟨false, h⟩
    · refine ⟨true, ?_⟩
      change (1 / 2 : ℝ≥0∞) ≤ μ {x | T x ≠ true}
      rw [hst]
      have hsum : μ s + μ sᶜ = 1 := by
        rw [measure_add_measure_compl hs, measure_univ]
      by_contra hn
      have hh : μ s + μ sᶜ < (1 / 2 : ℝ≥0∞) + 1 / 2 := by
        have h₁ := lt_of_not_ge h
        have h₂ := lt_of_not_ge hn
        first
        | exact ENNReal.add_lt_add h₁ h₂
        | gcongr
      have ht : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
        first
        | exact ENNReal.add_halves 1
        | exact ENNReal.one_half_add_one_half
        | have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 1 / 2 := by
            rw [ENNReal.coe_div] <;> norm_num
          rw [← hhalf, ← ENNReal.coe_add]
          exact_mod_cast (show (1 / 2 : ℝ≥0) + 1 / 2 = 1 by norm_num)
      rw [hsum, ht] at hh
      exact (lt_irrefl _ hh)
