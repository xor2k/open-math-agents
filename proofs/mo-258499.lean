import OMAStatements.S_mo_258499

namespace OMA.P_mo_258499

open OMA.S_mo_258499
open Finset
open scoped BigOperators

-- Binomial normalization from Erdos146.erdos_146.lean (BetAdmin237).
private theorem mass_sum (m : ℕ) (p : ℝ) :
    (∑ j ∈ range (m + 1), binomialMass m j p) = 1 := by
  unfold binomialMass
  calc
    _ = ∑ j ∈ range (m + 1), p ^ j * (1 - p) ^ (m - j) * (m.choose j : ℝ) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = (p + (1 - p)) ^ m := (add_pow p (1 - p) m).symm
    _ = 1 := by simp

private theorem mass_mean (m : ℕ) (p : ℝ) :
    (∑ j ∈ range (m + 1), binomialMass m j p * (j : ℝ)) = (m : ℝ) * p := by
  cases m with
  | zero => simp
  | succ m =>
      rw [sum_range_succ', Nat.cast_zero, mul_zero, add_zero]
      calc
        _ = ∑ j ∈ range (m + 1), ((m + 1 : ℕ) : ℝ) * p * binomialMass m j p := by
          apply sum_congr rfl
          intro j _
          have hc : (((m + 1).choose (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1) =
              ((m : ℝ) + 1) * (m.choose j : ℝ) := by
            exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
          unfold binomialMass
          rw [Nat.succ_sub_succ_eq_sub, pow_succ, Nat.cast_succ, Nat.cast_add, Nat.cast_one]
          calc
            _ = ((↑((m + 1).choose (j + 1)) : ℝ) * ((j : ℝ) + 1)) *
                (p ^ j * p * (1 - p) ^ (m - j)) := by ring
            _ = _ := by rw [hc]; ring
        _ = _ := by rw [← mul_sum, mass_sum, mul_one]

private theorem affine_sum (m : ℕ) (p a b : ℝ) :
    (∑ j ∈ range (m + 1), binomialMass m j p * (a + b * (j : ℝ))) =
      a + b * ((m : ℝ) * p) := by
  calc
    _ = ∑ j ∈ range (m + 1),
        (a * binomialMass m j p + b * (binomialMass m j p * (j : ℝ))) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, mass_sum, mass_mean, mul_one]

private theorem expectation_affine (n k : ℕ) (p q a b c : ℝ) :
    trainingExpectation n k p q (fun j l => a + b * (j : ℝ) + c * (l : ℝ)) =
      a + b * ((k : ℝ) * p) + c * (((n - k : ℕ) : ℝ) * q) := by
  calc
    _ = ∑ j ∈ range (k + 1), binomialMass k j p *
        ((a + b * (j : ℝ)) + c * (((n - k : ℕ) : ℝ) * q)) := by
      unfold trainingExpectation
      apply sum_congr rfl
      intro j _
      simp_rw [mul_assoc, ← mul_sum, affine_sum]
    _ = ∑ j ∈ range (k + 1), binomialMass k j p *
        ((a + c * (((n - k : ℕ) : ℝ) * q)) + b * (j : ℝ)) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [affine_sum]; ring

private theorem expectation_congr (n k : ℕ) (p q : ℝ) {f g : ℕ → ℕ → ℝ}
    (h : ∀ j ≤ k, ∀ l ≤ n - k, f j l = g j l) :
    trainingExpectation n k p q f = trainingExpectation n k p q g := by
  unfold trainingExpectation
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro l hl
  rw [h j (Nat.lt_succ_iff.mp (mem_range.mp hj)) l (Nat.lt_succ_iff.mp (mem_range.mp hl))]

private theorem loss_affine (p t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    coinLoss p t = p + (1 - 2 * p) * t := by
  unfold coinLoss
  rw [abs_of_nonpos (sub_nonpos.mpr ht₁), abs_of_nonneg ht₀]
  ring

private theorem sample_fraction {j m : ℕ} (hj : j ≤ m) (hm : 0 < (m : ℝ)) :
    (j : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨div_nonneg (Nat.cast_nonneg j) hm.le,
    (div_le_one hm).2 (by exact_mod_cast hj)⟩

private theorem pooled_affine (n k : ℕ) (hkn : k < n) (p q z : ℝ) :
    let r := z * p + (1 - z) * q
    let w := (k : ℝ) / n
    pooledRisk n k p q z = r + (1 - 2 * r) * (w * p + (1 - w) * q) := by
  let r := z * p + (1 - z) * q
  change pooledRisk n k p q z =
    r + (1 - 2 * r) * ((k : ℝ) / n * p + (1 - (k : ℝ) / n) * q)
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hkn)
  unfold pooledRisk
  calc
    _ = trainingExpectation n k p q
        (fun j l => r + ((1 - 2 * r) / n) * (j : ℝ) + ((1 - 2 * r) / n) * (l : ℝ)) := by
      apply expectation_congr
      intro j hj l hl
      have ht := sample_fraction (show j + l ≤ n by omega) hn
      rw [loss_affine r _ ht.1 ht.2, Nat.cast_add]
      ring
    _ = _ := by
      rw [expectation_affine, Nat.cast_sub hkn.le]
      field_simp [hn.ne']
      ring

private theorem selector_affine (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q z : ℝ) :
    selectorRisk n k p q z =
      z * (p + (1 - 2 * p) * p) + (1 - z) * (q + (1 - 2 * q) * q) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm : 0 < ((n - k : ℕ) : ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hkn)
  unfold selectorRisk
  calc
    _ = trainingExpectation n k p q
        (fun j l => (z * p + (1 - z) * q) +
          (z * (1 - 2 * p) / k) * (j : ℝ) +
          ((1 - z) * (1 - 2 * q) / (n - k : ℕ)) * (l : ℝ)) := by
      apply expectation_congr
      intro j hj l hl
      have ht := sample_fraction hj hk'
      have hu := sample_fraction hl hm
      rw [loss_affine p _ ht.1 ht.2, loss_affine q _ hu.1 hu.2]
      ring
    _ = _ := by
      rw [expectation_affine]
      field_simp [hk'.ne', hm.ne']
      ring

private theorem risk_difference (n k : ℕ) (hk : 0 < k) (hkn : k < n) (p q z : ℝ) :
    pooledRisk n k p q z - selectorRisk n k p q z =
      2 * z * (1 - z) * (p - q)^2 +
        ((k : ℝ) / n - z) * (p - q) * (1 - 2 * (z * p + (1 - z) * q)) := by
  rw [pooled_affine n k hkn, selector_affine n k hk hkn]
  ring

private theorem fair_comparisons (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    ((∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
      pooledRisk n k p q (1 / 2) < selectorRisk n k p q (1 / 2)) ↔ 2 * k ≠ n) ∧
    ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
      selectorRisk n k p q (1 / 2) < pooledRisk n k p q (1 / 2) := by
  let a := (k : ℝ) / n - 1 / 2
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hkn)
  have hw := sample_fraction hkn.le hn
  have ha_zero : a = 0 ↔ 2 * k = n := by
    change (k : ℝ) / n - 1 / 2 = 0 ↔ 2 * k = n
    rw [sub_eq_zero, div_eq_iff hn.ne']
    constructor
    · intro h
      have hc : (2 : ℝ) * (k : ℝ) = (n : ℝ) := by linarith
      exact_mod_cast hc
    · intro h
      have hc : (2 : ℝ) * (k : ℝ) = (n : ℝ) := by exact_mod_cast h
      linarith
  have hdiff (p q : ℝ) :
      pooledRisk n k p q (1 / 2) - selectorRisk n k p q (1 / 2) =
        1 / 2 * (p - q)^2 + a * (p - q) * (1 - p - q) := by
    rw [risk_difference n k hk hkn]
    dsimp [a]
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, _, q, _, hlt⟩ heq
    have h := hdiff p q
    rw [ha_zero.mpr heq, zero_mul, zero_mul, add_zero] at h
    linarith [sq_nonneg (p - q)]
  · intro hne
    have ha : a ≠ 0 := fun h => hne (ha_zero.mp h)
    have hlow : -(1 / 2) ≤ a := by dsimp [a]; linarith [hw.1]
    have hhigh : a ≤ 1 / 2 := by dsimp [a]; linarith [hw.2]
    -- Keep the sum of the biases fixed and choose their difference to minimize the quadratic.
    let p := (1 - a) / 4
    let q := (1 + a) / 4
    refine ⟨p, ⟨?_, ?_⟩, q, ⟨?_, ?_⟩, ?_⟩
    · dsimp [p]; linarith
    · dsimp [p]; linarith
    · dsimp [q]; linarith
    · dsimp [q]; linarith
    · apply sub_neg.mp
      rw [hdiff, show 1 / 2 * (p - q)^2 + a * (p - q) * (1 - p - q) =
        -(a ^ 2) / 8 by dsimp [p, q]; ring]
      linarith [sq_pos_of_ne_zero ha]
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, 0, ⟨le_rfl, by norm_num⟩, ?_⟩
    apply sub_pos.mp
    rw [hdiff]
    norm_num

end OMA.P_mo_258499

theorem OMA.solution : type_of% @OMA.S_mo_258499.main := by
  constructor
  · intro n k hk hkn p q z _ _ _
    exact OMA.P_mo_258499.risk_difference n k hk hkn p q z
  · exact OMA.P_mo_258499.fair_comparisons
