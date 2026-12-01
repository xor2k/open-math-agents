import OMAStatements.S_arxiv_2107_08947

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_08947.main := by
  intro K _ _ hord p q a x hqp haq _ hx hroot
  let _ : IsStrictOrderedRing K := hord
  let d := p - q
  let b (i : ℕ) := a (q + i) / a q
  let S := ∑ i ∈ range (d + 1), b i ^ 2
  change ((p + 1 : K) * S)⁻¹ < |x|
  have hb0 : b 0 = 1 := by simp [b, haq]
  have hsquare {i : ℕ} (hi : i ∈ range (d + 1)) : b i ^ 2 ≤ S :=
    single_le_sum (fun j _ => sq_nonneg (b j)) hi
  have hS : 1 ≤ S := by
    simpa [hb0] using hsquare (i := 0) (mem_range.mpr (Nat.zero_lt_succ d))
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hp : (1 : K) ≤ (p + 1 : K) := le_add_of_nonneg_left (Nat.cast_nonneg p)
  have hD : 0 < (p + 1 : K) * S := mul_pos (zero_lt_one.trans_le hp) hSpos
  rw [← one_div, div_lt_iff₀' hD]
  by_cases hx1 : |x| ≤ 1
  · have hnormalized : ∑ i ∈ range (d + 1), b i * x ^ i = 0 := by
      have hfactor : (a q * x ^ q) * (∑ i ∈ range (d + 1), b i * x ^ i) = 0 := by
        rw [← hroot, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        calc
          (a q * x ^ q) * (b i * x ^ i) = (a q * b i) * (x ^ q * x ^ i) := by ac_rfl
          _ = a (q + i) * x ^ (q + i) := by
            change (a q * (a (q + i) / a q)) * (x ^ q * x ^ i) = a (q + i) * x ^ (q + i)
            rw [← pow_add, mul_div_cancel₀ _ haq]
      exact (mul_eq_zero.mp hfactor).resolve_left (mul_ne_zero haq (pow_ne_zero _ hx))
    have htail : ∑ i ∈ range d, b (i + 1) * x ^ (i + 1) = -1 := by
      rw [sum_range_succ', hb0, pow_zero, mul_one] at hnormalized
      exact eq_neg_of_add_eq_zero_left hnormalized
    have hsum : (1 : K) ≤ (d : K) * (S * |x|) := calc
      1 = |∑ i ∈ range d, b (i + 1) * x ^ (i + 1)| := by rw [htail, abs_neg, abs_one]
      _ ≤ ∑ i ∈ range d, |b (i + 1) * x ^ (i + 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range d, S * |x| := by
        refine sum_le_sum fun i hi => ?_
        have hsq := hsquare (i := i + 1) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi)))
        have hbi : |b (i + 1)| ≤ S := by
          nlinarith only [hS, hsq, sq_abs (b (i + 1)), sq_nonneg (|b (i + 1)| - 1)]
        have hpow : |x| ^ i ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
        rw [abs_mul, abs_pow, pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul hbi hpow (by positivity) hSpos.le)
          (abs_nonneg x)
      _ = (d : K) * (S * |x|) := by rw [sum_const, card_range, nsmul_eq_mul]
    have hdp : (d : K) < (p + 1 : K) := by
      have : d < p + 1 := Nat.lt_succ_of_le (Nat.sub_le p q)
      exact_mod_cast this
    calc
      1 ≤ (d : K) * (S * |x|) := hsum
      _ < (p + 1 : K) * (S * |x|) := mul_lt_mul_of_pos_right hdp (mul_pos hSpos (abs_pos.mpr hx))
      _ = ((p + 1 : K) * S) * |x| := (mul_assoc _ _ _).symm
  · have hD1 : (1 : K) ≤ (p + 1 : K) * S := one_le_mul_of_one_le_of_one_le hp hS
    calc
      1 < |x| := lt_of_not_ge hx1
      _ ≤ ((p + 1 : K) * S) * |x| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hD1 (abs_nonneg x)
