import OMAReductions.R_oeis_a329107_R1
import Mathlib

/-!
The normalized numerator is a partial sum of rational numbers. Bounds on the
coefficients of the two quadratic powers give a geometric majorant for the
absolute values of the summands. The partial sum through index 3 exceeds the
entire remaining majorant.
-/

namespace OMA.OeisA329107

open OMA.S_oeis_a329107 Polynomial

private noncomputable def quad (b c : ℤ) : ℤ[X] := X ^ 2 + C b * X + C c

private lemma coeff_quad_mul (b c : ℤ) (p : ℤ[X]) (j : ℕ) :
    (quad b c * p).coeff j =
      (if 2 ≤ j then p.coeff (j - 2) else 0) +
      b * (if 1 ≤ j then p.coeff (j - 1) else 0) + c * p.coeff j := by
  simp only [quad, add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [← pow_one (X : ℤ[X]), coeff_X_pow_mul']

private lemma coeff_quad (b c : ℤ) (j : ℕ) :
    (quad b c).coeff j = if j = 0 then c else if j = 1 then b else if j = 2 then 1 else 0 := by
  simp only [quad, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  rcases j with _ | _ | _ | j <;> simp

/-- Each multiplication by the quadratic increases an absolute coefficient bound
by at most the sum of the absolute values of its three coefficients. -/
private lemma coeff_quad_pow_le (b c M : ℤ)
    (h₁ : 1 ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) (k j : ℕ) :
    |((quad b c) ^ (k + 1)).coeff j| ≤ M * (1 + |b| + |c|) ^ k := by
  induction k generalizing j with
  | zero =>
    simp only [Nat.zero_add, pow_one, pow_zero, mul_one, coeff_quad]
    split_ifs
    · exact hc
    · exact hb
    · simpa using h₁
    · simpa using (by omega : 0 ≤ M)
  | succ k ih =>
    rw [pow_succ' (quad b c) (k + 1), coeff_quad_mul, pow_succ (1 + |b| + |c|) k]
    let p := (quad b c) ^ (k + 1)
    let bound := M * (1 + |b| + |c|) ^ k
    let shifted (d : ℕ) := if d ≤ j then p.coeff (j - d) else 0
    have hshift (d : ℕ) : |shifted d| ≤ bound := by
      dsimp only [shifted]
      split_ifs
      · exact ih _
      · simpa using (abs_nonneg _).trans (ih 0)
    rw [← mul_assoc M]
    change |shifted 2 + b * shifted 1 + c * p.coeff j| ≤ bound * (1 + |b| + |c|)
    calc
      _ ≤ |shifted 2 + b * shifted 1| + |c * p.coeff j| := abs_add_le _ _
      _ ≤ |shifted 2| + |b| * |shifted 1| + |c| * |p.coeff j| := by
        simpa only [abs_mul] using
          add_le_add (abs_add_le (shifted 2) (b * shifted 1)) (le_refl |c * p.coeff j|)
      _ ≤ bound + |b| * bound + |c| * bound :=
        add_le_add (add_le_add (hshift 2)
          (mul_le_mul_of_nonneg_left (hshift 1) (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left (ih j) (abs_nonneg _))
      _ = _ := by ring

private noncomputable def term (k : ℕ) : ℚ :=
  (840 * k + 197) * (-1) ^ k * (T k 8 1 : ℚ) * (T k 5 (-5) : ℚ) ^ 2 / 2430 ^ k

private def tailBound (k : ℕ) : ℚ :=
  (1680 * k + 2074) * (1 / 2) ^ k / 5

private lemma tailBound_step (k : ℕ) :
    tailBound k = (840 * k + 197) * (1 / 2) ^ k / 5 + tailBound (k + 1) := by
  unfold tailBound
  push_cast
  rw [pow_succ]
  ring

private lemma abs_term_le (k : ℕ) (hk : 0 < k) :
    |term k| ≤ (840 * k + 197) * (1 / 2) ^ k / 5 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h8 : |(T (j + 1) 8 1 : ℚ)| ≤ 8 * 10 ^ j := by
    exact_mod_cast (show |T (j + 1) 8 1| ≤ 8 * 10 ^ j by
      simpa [T, quad] using
        coeff_quad_pow_le 8 1 8 (by norm_num) (by norm_num) (by norm_num) j (j + 1))
  have h5 : |(T (j + 1) 5 (-5) : ℚ)| ≤ 5 * 11 ^ j := by
    exact_mod_cast (show |T (j + 1) 5 (-5)| ≤ 5 * 11 ^ j by
      simpa [T, quad] using
        coeff_quad_pow_le 5 (-5) 5 (by norm_num) (by norm_num) (by norm_num) j (j + 1))
  have hw : (0 : ℚ) ≤ 840 * (↑(j + 1) : ℚ) + 197 := by positivity
  calc
    |term (j + 1)| =
        (840 * (↑(j + 1) : ℚ) + 197) * |(T (j + 1) 8 1 : ℚ)| *
          |(T (j + 1) 5 (-5) : ℚ)| ^ 2 / 2430 ^ (j + 1) := by
      simp only [term, abs_div, abs_mul, abs_pow, abs_of_nonneg hw, abs_neg, abs_one, one_pow,
        mul_one, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2430)]
    _ ≤ (840 * (↑(j + 1) : ℚ) + 197) * (8 * 10 ^ j) *
          (5 * 11 ^ j) ^ 2 / 2430 ^ (j + 1) := by
      gcongr
    _ = (840 * (↑(j + 1) : ℚ) + 197) * (200 / 2430) * (1210 / 2430) ^ j := by
      have hpow : ((11 : ℚ) ^ j) ^ 2 = (11 ^ 2) ^ j := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [mul_pow (5 : ℚ), hpow, div_pow, pow_succ (2430 : ℚ),
        show (1210 : ℚ) = 10 * 11 ^ 2 by norm_num, mul_pow]
      ring
    _ ≤ (840 * (↑(j + 1) : ℚ) + 197) * (1 / 10) * (1 / 2) ^ j := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (by norm_num) hw)
        (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
    _ = _ := by rw [pow_succ]; ring

private lemma T_zero (b c : ℤ) : T 0 b c = 1 := by simp [T]

private lemma T_one (b c : ℤ) : T 1 b c = b := by
  change ((quad b c) ^ 1).coeff 1 = b
  simp [coeff_quad]

private lemma T_two (b c : ℤ) : T 2 b c = b ^ 2 + 2 * c := by
  change ((quad b c) ^ 2).coeff 2 = _
  rw [pow_succ' (quad b c) 1, pow_one]
  norm_num [coeff_quad_mul, coeff_quad]
  ring

private lemma T_three (b c : ℤ) : T 3 b c = b ^ 3 + 6 * b * c := by
  change ((quad b c) ^ 3).coeff 3 = _
  rw [pow_succ' (quad b c) 2, pow_succ' (quad b c) 1, pow_one]
  norm_num [coeff_quad_mul, coeff_quad]
  ring

/-- The partial sum through index 3 exceeds the tail bound, which decreases
by at least the absolute value of each newly added term. -/
private lemma tailBound_lt_sum (n : ℕ) (hn : 4 ≤ n) :
    tailBound n < ∑ k ∈ Finset.range n, term k := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [Finset.sum_range_succ, term, tailBound, T_zero, T_one, T_two, T_three]
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    have hterm := (abs_le.mp (abs_term_le n (by omega))).1
    linarith only [tailBound_step n, hterm, ih]

private lemma sum_pos (n : ℕ) (hn : 1 ≤ n) :
    0 < ∑ k ∈ Finset.range n, term k := by
  by_cases h : 4 ≤ n
  · exact lt_trans (by unfold tailBound; positivity) (tailBound_lt_sum n h)
  · interval_cases n <;> norm_num [Finset.sum_range_succ, term, T_zero, T_one, T_two]

end OMA.OeisA329107

open OMA.S_oeis_a329107 in
theorem OMA.solution : OMA.R_oeis_a329107_R1.H2 := by
  intro n hn
  have heq : (2430 : ℚ) ^ (n - 1) * (∑ k ∈ Finset.range n, OeisA329107.term k) =
      (↑(∑ k ∈ Finset.range n,
        ((840 * k + 197) * (-1 : ℤ) ^ k * 2430 ^ (n - 1 - k) * T k 8 1 * T k 5 (-5) ^ 2 : ℤ))) := by
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have h : n - 1 = (n - 1 - k) + k := by omega
    conv_lhs => rw [h, pow_add]
    push_cast
    unfold OeisA329107.term
    field_simp
  have hpos := mul_pos (by positivity : 0 < (2430 : ℚ) ^ (n - 1)) (OeisA329107.sum_pos n hn)
  rw [heq] at hpos
  exact_mod_cast hpos
