import OMAStatements.S_mo_487279
import Mathlib

namespace H487279
open Filter MeasureTheory OMA.S_mo_487279
open scoped Topology ENNReal

lemma sum_gcd (n k : ℕ) (hn : n ≠ 0) :
    (∑ j ∈ Finset.range k, n.gcd (j + 1)) = ∑ d ∈ n.divisors, d.totient * (k / d) := by
  have h1 : ∀ j ∈ Finset.range k, n.gcd (j+1) =
      ∑ d ∈ n.divisors, if d ∣ j + 1 then d.totient else 0 := by
    intro j _
    rw [← Finset.sum_filter, ← Nat.sum_totient (n.gcd (j+1))]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h1, hn⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left hn⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.card_multiples, mul_comm]

lemma tend_div (d : ℕ) (hd : 0 < d) :
    Tendsto (fun k : ℕ => (((k / d : ℕ) : ℝ) / k)) atTop (𝓝 (1 / d)) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hx : Tendsto (fun k : ℕ => (k : ℝ) / d) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hdR
  have h2 := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hx).mul_const (1 / (d:ℝ))
  rw [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  simp only [Function.comp_apply]
  rw [Nat.floor_div_eq_div]
  field_simp

lemma tend_avg (i : ℕ) : Tendsto (fun k => averages k i) atTop (𝓝 (gcdMean i)) := by
  have e : ∀ k, averages k i = ∑ d ∈ (i+1).divisors, (d.totient : ℝ) * (((k / d : ℕ) : ℝ) / k) := by
    intro k
    unfold averages
    have := sum_gcd (i+1) k (Nat.succ_ne_zero i)
    have h' : (∑ j ∈ Finset.range k, ((i + 1).gcd (j + 1) : ℝ)) =
        ∑ d ∈ (i+1).divisors, (d.totient : ℝ) * ((k / d : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [h', Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  simp_rw [e]
  unfold gcdMean
  apply tendsto_finsetSum
  intro d hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have := (tend_div d hd0).const_mul (d.totient : ℝ)
  simpa [div_eq_mul_inv] using this

lemma weight_toReal (i : ℕ) : (weight i).toReal = (1/2 : ℝ) ^ (i+1) := by
  unfold weight; rw [ENNReal.toReal_ofReal (by positivity)]

lemma weight_ne_top (i : ℕ) : weight i ≠ ∞ := ENNReal.ofReal_ne_top

lemma gcdMean_nonneg (i : ℕ) : 0 ≤ gcdMean i := by
  unfold gcdMean; positivity

lemma gcdMean_le (i : ℕ) : gcdMean i ≤ i + 1 := by
  unfold gcdMean
  calc (∑ d ∈ (i + 1).divisors, (d.totient : ℝ) / d) ≤ ∑ d ∈ (i + 1).divisors, (1:ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd0 : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
        rw [div_le_one hd0]
        exact_mod_cast Nat.totient_le d
    _ = ((i+1).divisors.card : ℝ) := by simp
    _ ≤ i + 1 := by exact_mod_cast Nat.card_divisors_le_self (i+1)

lemma summ_geo : Summable (fun i : ℕ => (1/2 : ℝ) ^ (i+1)) := by
  simpa [pow_succ] using (summable_geometric_two).mul_right (1/2 : ℝ)

lemma summ_poly : Summable (fun i : ℕ => ((i:ℝ) + 1) ^ 2 * (1/2 : ℝ) ^ (i+1)) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := 1/2) (by norm_num)
  have h2 := (summable_nat_add_iff 1).mpr h
  exact h2.congr (fun i => by push_cast; ring)

end H487279

open Filter MeasureTheory H487279 OMA.S_mo_487279 in
theorem OMA.solution : type_of% @OMA.S_mo_487279.main := by
  have hmeas : ∀ f : ℕ → ℝ, Measurable f := fun f => measurable_of_countable f
  have hprob : IsProbabilityMeasure law := by
    constructor
    unfold law
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    unfold weight
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) summ_geo]
    have : ∑' i : ℕ, (1/2 : ℝ) ^ (i+1) = 1 := by
      simp_rw [pow_succ]
      rw [tsum_mul_right, tsum_geometric_two]; norm_num
    rw [this, ENNReal.ofReal_one]
  refine ⟨hprob, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendstoInMeasure_of_tendsto_ae (fun n => (hmeas _).aestronglyMeasurable)
      (ae_of_all _ tend_avg)
  · unfold law
    rw [Measure.map_sum (hmeas _).aemeasurable]
    congr 1; funext i
    rw [Measure.map_smul, Measure.map_dirac' (hmeas _)]
  · unfold law
    apply integrable_sum_dirac weight_ne_top
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (summ_poly)
    rw [weight_toReal, Real.norm_of_nonneg (gcdMean_nonneg i)]
    have h1 := gcdMean_le i
    have h0 := gcdMean_nonneg i
    have : (0:ℝ) < (1/2:ℝ)^(i+1) := by positivity
    have : gcdMean i ≤ ((i:ℝ)+1)^2 := by nlinarith
    nlinarith
  · unfold law
    rw [integral_sum_dirac weight_ne_top]
    rfl
  · unfold law
    apply integrable_sum_dirac weight_ne_top
    set M := |mean|
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      ((summ_poly.mul_left 2).add (summ_geo.mul_left (2 * M ^ 2)))
    rw [weight_toReal, Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := gcdMean_le i
    have h0 := gcdMean_nonneg i
    have hp : (0:ℝ) < (1/2:ℝ)^(i+1) := by positivity
    have hM : |gcdMean i - mean| ≤ (i + 1) + M := by
      calc |gcdMean i - mean| ≤ |gcdMean i| + |mean| := abs_sub _ _
        _ ≤ (i + 1) + M := by rw [abs_of_nonneg h0]; linarith
    have hsq : (gcdMean i - mean) ^ 2 ≤ 2 * ((i:ℝ)+1)^2 + 2 * M^2 := by
      have hM0 : 0 ≤ M := abs_nonneg _
      have : (gcdMean i - mean) ^ 2 = |gcdMean i - mean| ^ 2 := (sq_abs _).symm
      rw [this]
      have ha := abs_nonneg (gcdMean i - mean)
      have := pow_le_pow_left₀ ha hM 2
      nlinarith [sq_nonneg ((i:ℝ)+1 - M)]
    nlinarith
  · unfold law
    rw [integral_sum_dirac weight_ne_top]
    rfl
