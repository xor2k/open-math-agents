import OMAStatements.S_mo_80784

open OMA.S_mo_80784 Polynomial

namespace OMA.P80784

theorem crit_val {K : Type} [Field K] (A B : K) (p q : ℕ) (hA : A ≠ 0) (hB : B ≠ 0) (hS : A + B ≠ 0) :
    (A + B) ^ (p + q) / (A ^ p * B ^ q) * (A / (A + B)) ^ p * (B / (A + B)) ^ q = 1 := by
  rw [div_pow, div_pow, pow_add]
  field_simp

theorem part1 (K : Type) [Field K] [CharZero K] (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
      (belyi K m n).eval 0 = 0 ∧ (belyi K m n).eval 1 = 0 ∧
      (belyi K m n).eval ((m : K) / ((m + n : ℕ) : K)) = 1 ∧
      (∀ x : K, (derivative (belyi K m n)).eval x = 0 →
        x = 0 ∨ x = 1 ∨ x = (m : K) / ((m + n : ℕ) : K)) ∧
      (∀ x : K, (derivative (belyi K m n)).eval x = 0 →
        (belyi K m n).eval x = 0 ∨ (belyi K m n).eval x = 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
  have hA : ((a + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  have hB : ((b + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
  have hSn : ((a + 1 + (b + 1) : ℕ) : K) = ((a + 1 : ℕ) : K) + ((b + 1 : ℕ) : K) := by push_cast; ring
  have hS : ((a + 1 + (b + 1) : ℕ) : K) ≠ 0 := by exact_mod_cast (by omega : a + 1 + (b + 1) ≠ 0)
  obtain ⟨c, hc⟩ : ∃ c : K, c = ((a + 1 + (b + 1) : ℕ) : K) ^ (a + 1 + (b + 1)) /
      (((a + 1 : ℕ) : K) ^ (a + 1) * ((b + 1 : ℕ) : K) ^ (b + 1)) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hc]; exact div_ne_zero (pow_ne_zero _ hS) (mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB))
  have hbel : belyi K (a + 1) (b + 1) = C c * X ^ (a + 1) * (1 - X) ^ (b + 1) := by
    rw [hc]; rfl
  have hev : ∀ x : K, (belyi K (a + 1) (b + 1)).eval x = c * x ^ (a + 1) * (1 - x) ^ (b + 1) := by
    intro x; rw [hbel]; simp
  have hder : ∀ x : K, (derivative (belyi K (a + 1) (b + 1))).eval x =
      c * x ^ a * (1 - x) ^ b * (((a + 1 : ℕ) : K) - ((a + 1 + (b + 1) : ℕ) : K) * x) := by
    intro x
    rw [hbel]
    simp only [derivative_mul, derivative_C, derivative_X_pow_succ, derivative_pow_succ, derivative_sub,
      derivative_one, derivative_X, eval_mul, eval_add, eval_C, eval_pow, eval_X, eval_sub, eval_one,
      eval_zero, zero_mul, zero_add]
    push_cast
    ring
  have hlam : (1 : K) - ((a + 1 : ℕ) : K) / ((a + 1 + (b + 1) : ℕ) : K) =
      ((b + 1 : ℕ) : K) / ((a + 1 + (b + 1) : ℕ) : K) := by
    rw [hSn] at hS ⊢
    field_simp
    ring
  have h0 : (belyi K (a + 1) (b + 1)).eval 0 = 0 := by rw [hev]; simp
  have h1 : (belyi K (a + 1) (b + 1)).eval 1 = 0 := by rw [hev]; simp
  have h2 : (belyi K (a + 1) (b + 1)).eval (((a + 1 : ℕ) : K) / ((a + 1 + (b + 1) : ℕ) : K)) = 1 := by
    rw [hev, hlam, hc, hSn]
    rw [hSn] at hS
    exact crit_val _ _ _ _ hA hB hS
  have hcrit : ∀ x : K, (derivative (belyi K (a + 1) (b + 1))).eval x = 0 →
      x = 0 ∨ x = 1 ∨ x = ((a + 1 : ℕ) : K) / ((a + 1 + (b + 1) : ℕ) : K) := by
    intro x hx
    rw [hder] at hx
    rcases mul_eq_zero.1 hx with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h hc0
        · exact Or.inl (eq_zero_of_pow_eq_zero h)
      · right; left
        have := eq_zero_of_pow_eq_zero h
        linear_combination -this
    · right; right
      rw [eq_div_iff hS]
      linear_combination -h
  refine ⟨h0, h1, h2, hcrit, ?_⟩
  intro x hx
  rcases hcrit x hx with rfl | rfl | rfl
  · exact Or.inl h0
  · exact Or.inl h1
  · exact Or.inr h2

theorem part2 (q : ℚ) (h0 : q ≠ 0) (h1 : q ≠ 1) :
    (0 < q ∧ q < 1) ∨ (0 < 1 / q ∧ 1 / q < 1) ∨ (0 < q / (q - 1) ∧ q / (q - 1) < 1) := by
  rcases lt_or_gt_of_ne h0 with hq | hq
  · right; right
    have hq1 : q - 1 < 0 := by linarith
    refine ⟨div_pos_of_neg_of_neg hq hq1, ?_⟩
    rw [div_lt_one_of_neg hq1]
    linarith
  · rcases lt_or_gt_of_ne h1 with hq' | hq'
    · exact Or.inl ⟨hq, hq'⟩
    · right; left
      exact ⟨by positivity, (div_lt_one (by linarith)).2 hq'⟩

theorem part3 (q : ℚ) (h0 : 0 < q) (h1 : q < 1) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ q = (m : ℚ) / ((m + n : ℕ) : ℚ) := by
  have hnum : 0 < q.num := Rat.num_pos.mpr h0
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.pos
  have hq : (q.num : ℚ) / q.den = q := Rat.num_div_den q
  have hlt : q.num < q.den := by
    have : (q.num : ℚ) / q.den < 1 := by rw [hq]; exact h1
    rw [div_lt_one hden] at this
    exact_mod_cast this
  have e1 : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg hnum.le
  refine ⟨q.num.toNat, q.den - q.num.toNat, by omega, by omega, ?_⟩
  have e2 : q.num.toNat + (q.den - q.num.toNat) = q.den := by omega
  have e3 : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by exact_mod_cast e1
  rw [e2, e3, hq]

end OMA.P80784

theorem OMA.solution : type_of% @OMA.S_mo_80784.main :=
  ⟨OMA.P80784.part1, OMA.P80784.part2, OMA.P80784.part3⟩
