import OMAStatements.S_mo_124509

open OMA.S_mo_124509
open MeasureTheory
open scoped BigOperators

private theorem action_sum_le_one {a : ℝ} (ha : 0 ≤ a) (hhalf : a ≤ 1 / 2) :
    a + a ^ 2 ≤ 1 := by
  have hsq : a ^ 2 ≤ (1 / 2) * a := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hhalf ha
  linarith

private theorem mean_hazards_admissible {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ) (hA : AEMeasurable A μ)
    (hbound : ∀ᵐ ω ∂μ, A ω ∈ Set.Icc 0 (1 / 2)) :
    Admissible (fun _ => ∫ ω, A ω ∂μ) (fun _ => ∫ ω, A ω ^ 2 ∂μ) := by
  have hLp : MemLp A 2 μ := .of_bound hA.aestronglyMeasurable (1 / 2) <|
    hbound.mono fun ω hω => (Real.norm_of_nonneg hω.1).trans_le hω.2
  have hInt : Integrable A μ := hLp.integrable (by norm_num)
  have hIntSq := hLp.integrable_sq
  intro n
  refine ⟨integral_nonneg_of_ae (hbound.mono fun _ h => h.1),
    integral_nonneg (fun ω => sq_nonneg (A ω)), ?_, ?_⟩
  · rw [← integral_add hInt hIntSq]
    calc
      _ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
        integral_mono_ae (hInt.add hIntSq) (integrable_const _) <|
          hbound.mono fun _ h => action_sum_le_one h.1 h.2
      _ = 1 := by simp
  · have hvar := ProbabilityTheory.variance_nonneg A μ
    rw [ProbabilityTheory.variance_eq_sub hLp] at hvar
    exact sub_nonneg.mp hvar

private theorem success_lt_one {p q : ℕ → ℝ} (h : Admissible p q) :
    Summable (goodMass p q) ∧ success p q < 1 := by
  have halive : ∀ n, 0 ≤ alive p q n := by
    intro n
    induction n with
    | zero => simp [alive]
    | succ n ih =>
      rw [alive]
      exact mul_nonneg ih (by linarith [(h n).2.2.1])
  have hgood (n : ℕ) : 0 ≤ goodMass p q n := mul_nonneg (halive n) (h n).1
  have hbad (n : ℕ) : 0 ≤ badMass p q n := mul_nonneg (halive n) (h n).2.1
  have htel (n : ℕ) :
      (∑ i ∈ Finset.range n, (goodMass p q i + badMass p q i)) = 1 - alive p q n := by
    induction n with
    | zero => simp [alive]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, alive]
      unfold goodMass badMass
      ring
  have htotal (n : ℕ) : (∑ i ∈ Finset.range n, (goodMass p q i + badMass p q i)) ≤ 1 := by
    rw [htel]
    exact sub_le_self _ (halive n)
  have htotalSummable : Summable (fun n => goodMass p q n + badMass p q n) :=
    summable_of_sum_range_le (fun n => add_nonneg (hgood n) (hbad n)) htotal
  have hdom (n : ℕ) : goodMass p q n ≤ goodMass p q n + badMass p q n :=
    le_add_of_nonneg_right (hbad n)
  refine ⟨Summable.of_nonneg_of_le hgood hdom htotalSummable, ?_⟩
  by_cases hex : ∃ n, 0 < goodMass p q n
  · obtain ⟨n, hn⟩ := hex
    have hposAlive : 0 < alive p q n := pos_of_mul_pos_left hn (h n).1
    have hposP : 0 < p n := pos_of_mul_pos_right hn (halive n)
    have hposBad : 0 < badMass p q n :=
      mul_pos hposAlive ((pow_pos hposP 2).trans_le (h n).2.2.2)
    have hstrict : goodMass p q n < goodMass p q n + badMass p q n :=
      lt_add_of_pos_right _ hposBad
    exact (Summable.tsum_lt_tsum_of_nonneg hgood hdom hstrict htotalSummable).trans_le
      (htotalSummable.tsum_le_of_sum_range_le htotal)
  · have hzero (n : ℕ) : goodMass p q n = 0 :=
      le_antisymm (le_of_not_gt fun hn => hex ⟨n, hn⟩) (hgood n)
    simp [success, hzero]

private theorem constant_admissible (a : ℝ) (ha : 0 ≤ a) (hhalf : a ≤ 1 / 2) :
    Admissible (fun _ => a) (fun _ => a ^ 2) :=
  fun _ => ⟨ha, sq_nonneg a, action_sum_le_one ha hhalf, le_rfl⟩

private theorem constant_success (a : ℝ) (ha : 0 < a) (hhalf : a ≤ 1 / 2) :
    stationarySuccess a = 1 / (1 + a) := by
  have hr₀ : 0 ≤ 1 - a - a ^ 2 := by linarith [action_sum_le_one ha.le hhalf]
  have hr₁ : 1 - a - a ^ 2 < 1 := by linarith [sq_nonneg a]
  have halive (n : ℕ) : alive (fun _ => a) (fun _ => a ^ 2) n = (1 - a - a ^ 2) ^ n := by
    induction n with
    | zero => simp [alive]
    | succ n ih =>
      rw [alive, ih]
      exact (pow_succ (1 - a - a ^ 2) n).symm
  simp only [stationarySuccess, success, goodMass, halive, tsum_mul_right]
  rw [tsum_geometric_of_lt_one hr₀ hr₁, ← div_eq_inv_mul]
  have hden : 0 < 1 - (1 - a - a ^ 2) := by linarith
  have hden' : 0 < 1 + a := by linarith
  apply (div_eq_div_iff hden.ne' hden'.ne').mpr
  ring

private theorem constant_approximation (ε : ℝ) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 1 - ε < stationarySuccess a := by
  let a := min (1 / 2 : ℝ) ε
  have ha : 0 < a := lt_min (by norm_num) hε
  have hhalf : a ≤ 1 / 2 := min_le_left _ _
  have haε : a ≤ ε := min_le_right _ _
  refine ⟨a, ha, hhalf, ?_⟩
  rw [constant_success a ha hhalf, lt_div_iff₀ (by linarith : 0 < 1 + a)]
  nlinarith [mul_pos hε ha]

theorem OMA.solution : type_of% @OMA.S_mo_124509.main := by
  refine ⟨mean_hazards_admissible, fun _ _ h => success_lt_one h, constant_admissible,
    constant_success, constant_approximation, ?_, ?_, ?_⟩
  · constructor
    · rintro s ⟨p, q, hpq, rfl⟩
      exact (success_lt_one hpq).2.le
    · intro b hb
      by_contra! h
      obtain ⟨a, ha, hhalf, happrox⟩ := constant_approximation (1 - b) (sub_pos.mpr h)
      have hmem : stationarySuccess a ∈ {s : ℝ | ∃ p q : ℕ → ℝ, Admissible p q ∧
          success p q = s} := ⟨_, _, constant_admissible a ha.le hhalf, rfl⟩
      have hle := hb hmem
      linarith
  · simp [stationarySuccess, success, goodMass]
  · intro a
    have hbellman : bellmanAtOptimum a = 1 - a ^ 2 := by
      unfold bellmanAtOptimum
      ring
    rw [hbellman]
    exact ⟨sub_le_self _ (sq_nonneg a), fun h => sq_eq_zero_iff.mp (by linarith),
      fun h => by simp [h]⟩
