import OMAStatements.S_arxiv_1812_02032
open OMA.S_arxiv_1812_02032

lemma oma_binomial_1812 (p r j A B : ℕ) [Fact p.Prime]
    (hq : 1 < p ^ r) (hj : j < p ^ r) (hA : A ≤ j) (hB : B ≤ j) :
    ((j + A * (p ^ r - 1)).choose (j + B * (p ^ r - 1)) : ZMod p) =
      if A = B then 1 else 0 := by
  by_cases hab : A = B
  · subst B
    simp
  rw [if_neg hab]
  by_cases hlt : A < B
  · have hlt' : j + A * (p ^ r - 1) < j + B * (p ^ r - 1) := by
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hlt (by omega)) j
    rw [Nat.choose_eq_zero_of_lt hlt', Nat.cast_zero]
  have hba : B < A := by omega
  have repr (i : ℕ) (hi : i ≤ j) :
      j + i * (p ^ r - 1) = i * p ^ r + (j - i) := by
    have hh : p ^ r - 1 + 1 = p ^ r := by omega
    calc
      j + i * (p ^ r - 1) = i * (p ^ r - 1) + i * 1 + (j - i) := by omega
      _ = i * p ^ r + (j - i) := by rw [← Nat.mul_add, hh]
  rw [repr A hA, repr B hB, ← Polynomial.coeff_X_add_one_pow]
  have hpow :
      ((Polynomial.X : Polynomial (ZMod p)) + 1) ^ (A * p ^ r + (j - A)) =
        Polynomial.expand (ZMod p) (p ^ r) ((Polynomial.X + 1) ^ A) *
          (Polynomial.X + 1) ^ (j - A) := by
    rw [pow_add, Nat.mul_comm A, pow_mul, add_pow_char_pow _ _ p r]
    simp
  rw [hpow, Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  by_cases hx₁ : p ^ r ∣ x.1
  · have hxsum : x.1 + x.2 = B * p ^ r + (j - B) :=
      by simpa using hx
    by_cases hsmall : x.2 ≤ j - A
    · have hmod := congrArg (fun k : ℕ => k % (p ^ r)) hxsum
      have hxb : x.2 < p ^ r := by omega
      have hjb : j - B < p ^ r := by omega
      have hres : (B * p ^ r + (j - B)) % (p ^ r) = j - B := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hjb]
      change (x.1 + x.2) % (p ^ r) = _ at hmod
      rw [hres, Nat.add_mod, Nat.mod_eq_zero_of_dvd hx₁, zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt hxb] at hmod
      omega
    · rw [Polynomial.coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
        mul_zero]
  · rw [Polynomial.coeff_expand (by omega : 0 < p ^ r), if_neg hx₁, zero_mul]

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_02032.main := by
  intro p r j n hp hr hj hn
  let : Fact p.Prime := ⟨hp⟩
  have hq : 1 < p ^ r := one_lt_pow₀ hp.one_lt (by omega)
  have hj' : j < p ^ r := by omega
  ext a b
  have ha := a.isLt
  have hb := b.isLt
  have har : n - ((a : ℕ) + 1) ≤ j := by omega
  have hbr : n - ((b : ℕ) + 1) ≤ j := by omega
  have hav : (a : ℕ) ≤ j := by omega
  have hbv : (b : ℕ) ≤ j := by omega
  simp only [M, Matrix.of_apply]
  by_cases he : a = b
  · subst b
    rw [if_pos rfl, oma_binomial_1812 p r j _ _ hq hj' har hav]
    by_cases hs : (a : ℕ) + (a : ℕ) + 1 = n
    · have ht : n - ((a : ℕ) + 1) = (a : ℕ) := by omega
      simp [hs, ht]
    · have ht : n - ((a : ℕ) + 1) ≠ (a : ℕ) := by omega
      simp [hs, ht]
  · have ht : n - ((a : ℕ) + 1) ≠ n - ((b : ℕ) + 1) := by
      intro ht
      apply he
      apply Fin.ext
      omega
    rw [if_neg he, oma_binomial_1812 p r j _ _ hq hj' har hbr, if_neg ht,
      oma_binomial_1812 p r j _ _ hq hj' har hbv]
    by_cases hs : (a : ℕ) + (b : ℕ) + 1 = n
    · have hs' : n - ((a : ℕ) + 1) = (b : ℕ) := by omega
      simp [hs, hs', pow_succ]
    · have hs' : n - ((a : ℕ) + 1) ≠ (b : ℕ) := by omega
      simp [hs, hs']
