import OMAStatements.S_mo_413617

open OMA.S_mo_413617 Finset

namespace Counter

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 5]

lemma points (hc : Fintype.card F = 25) (a b : F) :
    (pointCount a b : F) = 1 + ∑ x : F, (x ^ 3 + a * x + b) ^ 12 := by
  have hn : ringChar F ≠ 2 := by rw [ringChar.eq F 5]; decide
  have hs (z : F) : (∑ y : F, if y ^ 2 = z then (1 : F) else 0) = z ^ 12 + 1 := by
    have h := congrArg (Int.cast : ℤ → F) (quadraticChar_card_sqrts hn z)
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_one,
      quadraticChar_eq_pow_of_char_ne_two' hn, hc] at h
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    convert h using 3
    ext y
    simp
  have hz := FiniteField.sum_pow_lt_card_sub_one F 0 (by omega)
  simp only [pow_zero] at hz
  unfold pointCount
  rw [card_filter, Nat.cast_add, Nat.cast_one, Nat.cast_sum, Fintype.sum_prod_type]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hs, sum_add_distrib, hz, add_zero]

lemma moment (hc : Fintype.card F = 25) (c d : F) (i j : ℕ) (h : i + j ≤ 36) :
    (∑ x : F, c * x ^ i * (d * x ^ j)) =
      if i + j = 24 then -(c * d) else 0 := by
  simp_rw [mul_mul_mul_comm c _ d, ← pow_add, ← mul_sum]
  split_ifs with e
  · rw [e]
    have he (x : F) : x ^ 24 = 1 - if x = 0 then 1 else 0 := by
      split_ifs with hx
      · simp [hx]
      · rw [sub_zero]
        simpa [hc] using FiniteField.pow_card_sub_one_eq_one x hx
    have hz := FiniteField.sum_pow_lt_card_sub_one F 0 (by omega)
    simp only [pow_zero] at hz
    simp only [he, sum_sub_distrib, hz, sum_ite_eq', mem_univ, if_true]
    ring
  · have hs : ∑ x : F, x ^ (i + j) = 0 := by
      by_cases hl : i + j < 24
      · exact FiniteField.sum_pow_lt_card_sub_one F _ (by omega)
      have hp (x : F) : x ^ (i + j) = x ^ (i + j - 24) := by
        calc
          _ = x ^ Fintype.card F * x ^ (i + j - 25) := by rw [← pow_add]; congr 1; omega
          _ = _ := by rw [FiniteField.pow_card, ← pow_succ']; congr 1; omega
      simp_rw [hp]
      exact FiniteField.sum_pow_lt_card_sub_one F _ (by omega)
    rw [hs, mul_zero]

lemma traceSum (hc : Fintype.card F = 25) (a b : F) :
    (∑ x : F, (x ^ 3 + a * x + b) ^ 12) = -((2 * a) ^ 5 * (2 * a)) := by
  have he (x : F) : (x ^ 3 + a * x + b) ^ 12 =
      (1 * x ^ 6 + (2 * a) * x ^ 4 + (2 * b) * x ^ 3 + a ^ 2 * x ^ 2 +
        (2 * a * b) * x ^ 1 + b ^ 2 * x ^ 0) ^ 5 *
      (1 * x ^ 6 + (2 * a) * x ^ 4 + (2 * b) * x ^ 3 + a ^ 2 * x ^ 2 +
        (2 * a * b) * x ^ 1 + b ^ 2 * x ^ 0) := by
    have h : (x ^ 3 + a * x + b) ^ 2 =
        1 * x ^ 6 + (2 * a) * x ^ 4 + (2 * b) * x ^ 3 + a ^ 2 * x ^ 2 +
        (2 * a * b) * x ^ 1 + b ^ 2 * x ^ 0 := by ring
    rw [← h, ← pow_succ, ← pow_mul]
  have add5 (u v : F) : (u + v) ^ 5 = u ^ 5 + v ^ 5 := map_add (frobenius F 5) u v
  have mul5 (u x : F) (i : ℕ) : (u * x ^ i) ^ 5 = u ^ 5 * x ^ (i * 5) := by
    rw [mul_pow, pow_mul]
  simp only [he, add5, mul5, add_mul, mul_add, sum_add_distrib]
  simp (disch := decide) only [moment hc]
  norm_num

lemma upper (hc : Fintype.card F = 25) (ht : (2 : F) ≠ 0) :
    equationCount F 21 ≤ 25 := by
  have hcard : (({0} : Finset F) ×ˢ (univ : Finset F)).card = 25 := by simp [hc]
  rw [← hcard]
  apply card_le_card
  rintro ⟨a,b⟩ hab
  have hp : pointCount a b = 21 := (mem_filter.mp hab).2.2
  have he := points hc a b
  rw [traceSum hc, hp] at he
  have hz : (5 : F) = 0 := by simpa using CharP.cast_eq_zero F 5
  have hn : ((21 : ℕ) : F) = 1 := by
    norm_num
    linear_combination 4 * hz
  rw [hn] at he
  have ha : (2 * a) ^ 5 * (2 * a) = 0 := by linear_combination he
  simp [ht] at ha
  simp [ha]

lemma lower : 7 / 3 ≤ hurwitz 75 := by
  let s : Finset (ℤ × ℤ × ℤ) := {(1,1,19), (3,3,7), (5,5,5)}
  have sub : s ⊆ reducedForms 75 := by
    intro x hx
    simp only [s, mem_insert, mem_singleton] at hx
    simp only [reducedForms, mem_filter, mem_product, mem_Icc]
    rcases hx with h | h | h <;> rw [h] <;> decide
  have hw : (∑ x ∈ s, formWeight x) = 7 / 3 := by
    norm_num [s, formWeight]
  rw [← hw]
  apply sum_le_sum_of_subset_of_nonneg sub
  rintro ⟨a,b,c⟩ _ _
  unfold formWeight
  dsimp
  split_ifs <;> norm_num

end Counter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413617.main) := by
  classical
  intro H
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := GaloisField 5 2
  letI : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 25 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 5 2 (by decide)
  have ht : (2 : F) ≠ 0 := by
    simpa using (show ((2 : ℕ) : F) ≠ 0 by rw [Ne, CharP.cast_eq_zero_iff F 5]; decide)
  have hu : (3 : F) ≠ 0 := by
    simpa using (show ((3 : ℕ) : F) ≠ 0 by rw [Ne, CharP.cast_eq_zero_iff F 5]; decide)
  have e := H F ht hu 21 (by norm_num [hc])
  have u : (equationCount F 21 : ℚ) ≤ 25 := by exact_mod_cast Counter.upper hc ht
  rw [e, hc] at u
  norm_num at u
  change 12 * hurwitz 75 ≤ 25 at u
  linarith [Counter.lower]
