import OMAStatements.S_mo_258235

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

open OMA.S_mo_258235

private lemma beta_cdf_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    cdf (betaMeasure a b) 1 = 1 := by
  let := isProbabilityMeasureBeta ha hb
  have hzero : (∫⁻ x in Ioi (1 : ℝ), betaPDF a b x) = 0 :=
    setLIntegral_eq_zero measurableSet_Ioi
      (fun x hx => betaPDF_eq_zero_of_one_le (mem_Ioi.mp hx).le)
  have htotal := lintegral_add_compl (betaPDF a b) (μ := volume)
    (measurableSet_Iic (a := (1 : ℝ)))
  rw [compl_Iic, hzero, add_zero, lintegral_betaPDF_eq_one ha hb] at htotal
  rw [cdf_eq_real, measureReal_def, betaMeasure, withDensity_apply _ measurableSet_Iic,
    htotal, ENNReal.toReal_one]

private lemma beta_quantile_properties {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ t ∈ Icc (0 : ℝ) 1, quantile a b t ∈ Icc (0 : ℝ) 1) ∧
      MonotoneOn (quantile a b) (Icc 0 1) := by
  let S (t : ℝ) := {x : ℝ | x ∈ Icc 0 1 ∧ t ≤ cdf (betaMeasure a b) x}
  have lowerBound (t : ℝ) : ∀ x ∈ S t, 0 ≤ x := fun _ hx => hx.1.1
  have bdd (t : ℝ) : BddBelow (S t) := ⟨0, lowerBound t⟩
  have hOne {t : ℝ} (ht : t ≤ 1) : 1 ∈ S t :=
    ⟨⟨zero_le_one, le_rfl⟩, (beta_cdf_one ha hb).symm ▸ ht⟩
  constructor
  · intro t ht
    exact ⟨le_csInf ⟨1, hOne ht.2⟩ (lowerBound t), csInf_le (bdd t) (hOne ht.2)⟩
  · intro s hs t ht hst
    exact csInf_le_csInf (bdd s) ⟨1, hOne ht.2⟩ (fun x hx => ⟨hx.1, hst.trans hx.2⟩)

private lemma monotone_grid_bounds (f : ℝ → ℝ) {n : ℕ} (hn : 0 < n)
    (hf : MonotoneOn f (Icc 0 1)) (h0 : 0 ≤ f 0) (h1 : f 1 ≤ 1) :
    let p := fun i : ℕ => (i : ℝ) / n
    let L := (∑ i ∈ Finset.range n, f (p i)) / n
    let R := (∑ i ∈ Finset.range n, f (p (i + 1))) / n
    L ≤ (∫ t in (0 : ℝ)..1, f t) ∧ (∫ t in (0 : ℝ)..1, f t) ≤ R ∧ R - L ≤ 1 / n := by
  intro p L R
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : p 0 = 0 := by simp [p]
  have hpn : p n = 1 := by simp [p, hnR.ne']
  have hp : Monotone p := fun i j hij =>
    div_le_div_of_nonneg_right (by exact_mod_cast hij) hnR.le
  have hp_mem {i : ℕ} (hi : i ≤ n) : p i ∈ Icc (0 : ℝ) 1 :=
    ⟨hp0 ▸ hp (Nat.zero_le i), hpn ▸ hp hi⟩
  have hp_step (i : ℕ) : p (i + 1) - p i = 1 / (n : ℝ) := by
    simp [p, Nat.cast_add, add_div]
  have hsub {i : ℕ} (hi : i < n) : Icc (p i) (p (i + 1)) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (hp_mem hi.le).1 (hp_mem hi).2
  have hInt (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (p i) (p (i + 1)) := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le (hp (Nat.le_succ i))]
    exact hf.mono (hsub hi)
  have hcell (i : ℕ) (hi : i < n) :
      f (p i) / n ≤ (∫ t in p i..p (i + 1), f t) ∧
        (∫ t in p i..p (i + 1), f t) ≤ f (p (i + 1)) / n := by
    have hc (c : ℝ) : (∫ _ in p i..p (i + 1), c) = c / n := by
      rw [intervalIntegral.integral_const, hp_step, smul_eq_mul, div_mul_eq_mul_div, one_mul]
    constructor
    · rw [← hc]
      exact intervalIntegral.integral_mono_on (hp (Nat.le_succ i)) intervalIntegrable_const
        (hInt i hi) (fun t ht => hf (hp_mem hi.le) (hsub hi ht) ht.1)
    · rw [← hc]
      exact intervalIntegral.integral_mono_on (hp (Nat.le_succ i)) (hInt i hi)
        intervalIntegrable_const (fun t ht => hf (hsub hi ht) (hp_mem hi) ht.2)
  have hsplit : (∑ i ∈ Finset.range n, ∫ t in p i..p (i + 1), f t) =
      ∫ t in (0 : ℝ)..1, f t := by
    simpa only [hp0, hpn] using intervalIntegral.sum_integral_adjacent_intervals hInt
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsplit]
    dsimp only [L]
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i hi => (hcell i (Finset.mem_range.mp hi)).1
  · rw [← hsplit]
    dsimp only [R]
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i hi => (hcell i (Finset.mem_range.mp hi)).2
  · dsimp only [L, R]
    rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => f (p i)), hp0, hpn]
    exact div_le_div_of_nonneg_right (by linarith) hnR.le

theorem OMA.solution : type_of% @OMA.S_mo_258235.main := by
  intro a₁ b₁ a₂ b₂ n ha₁ hb₁ ha₂ hb₂ hn f L R
  obtain ⟨hbounds₁, hmono₁⟩ := beta_quantile_properties ha₁ hb₁
  obtain ⟨hbounds₂, hmono₂⟩ := beta_quantile_properties ha₂ hb₂
  have hf : MonotoneOn f (Icc 0 1) := by
    intro s hs t ht hst
    exact mul_le_mul (hmono₁ hs ht hst) (hmono₂ hs ht hst) (hbounds₂ s hs).1 (hbounds₁ t ht).1
  have h0 : 0 ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : 1 ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hf0 : 0 ≤ f 0 := mul_nonneg (hbounds₁ 0 h0).1 (hbounds₂ 0 h0).1
  have hf1 : f 1 ≤ 1 := mul_le_one₀ (hbounds₁ 1 h1).2 (hbounds₂ 1 h1).1 (hbounds₂ 1 h1).2
  simpa only [L, R, Nat.cast_add, Nat.cast_one] using monotone_grid_bounds f hn hf hf0 hf1
