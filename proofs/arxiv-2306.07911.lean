import OMAStatements.S_arxiv_2306_07911

open Nat

private lemma doubleFactorial_two_mul_sub_one_mul_two_pow_mul_factorial (n : ℕ) :
    (2 * n - 1)‼ * 2 ^ n * n ! = (2 * n)! := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdf : (2 * (n + 1) - 1)‼ = (2 * n + 1) * (2 * n - 1)‼ := by
      cases n with
      | zero => simp
      | succ m =>
        have h1 : 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 := by omega
        have h2 : 2 * (m + 1) + 1 = (2 * (m + 1) - 1) + 2 := by omega
        rw [h1, Nat.doubleFactorial_add_two, h2]
    rw [hdf]
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hfac : (n + 1)! = (n + 1) * n ! := Nat.factorial_succ n
    have hfac2 : (2 * (n + 1))! = (2 * n + 2) * (2 * n + 1) * (2 * n)! := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hpow, hfac, hfac2, ← ih]
    ring

private lemma succ_factorial_mul_catalan_mul_factorial (n : ℕ) :
    (n + 1)! * catalan n * n ! = (2 * n)! := by
  have h1 : (n + 1) * catalan n = centralBinom n := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.mul_div_cancel' (succ_dvd_centralBinom n)
  have h2 : centralBinom n * (n ! * n !) = (2 * n)! := by
    rw [centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    rw [show 2 * n - n = n by omega] at this
    linarith
  calc (n + 1)! * catalan n * n !
      = n ! * ((n + 1) * catalan n) * n ! := by rw [Nat.factorial_succ]; ring
    _ = centralBinom n * (n ! * n !) := by rw [h1]; ring
    _ = (2 * n)! := h2

private lemma doubleFactorial_two_mul_sub_one_mul_two_pow_eq (n : ℕ) :
    (2 * n - 1)‼ * 2 ^ n = (n + 1)! * catalan n := by
  have h := (doubleFactorial_two_mul_sub_one_mul_two_pow_mul_factorial n).trans
    (succ_factorial_mul_catalan_mul_factorial n).symm
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n) h

private lemma num_eq_prod_mul_base (k m : ℕ) :
    (4 * (k + 1) + 2 * m - 3)‼ * 2 ^ (2 * (k + 1) + m - 1) =
      (∏ i ∈ Finset.range m, 2 * (4 * (k + 1) - 1 + 2 * i)) *
        ((4 * (k + 1) - 3)‼ * 2 ^ (2 * (k + 1) - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have h1 : 4 * (k + 1) + 2 * (m + 1) - 3 = (4 * (k + 1) + 2 * m - 3) + 2 := by omega
    have h2 : 4 * (k + 1) + 2 * m - 3 + 2 = 4 * (k + 1) - 1 + 2 * m := by omega
    have h3 : 2 * (k + 1) + (m + 1) - 1 = (2 * (k + 1) + m - 1) + 1 := by omega
    rw [h1, Nat.doubleFactorial_add_two, h2, h3, pow_succ]
    calc (4 * (k + 1) - 1 + 2 * m) * (4 * (k + 1) + 2 * m - 3)‼ *
          (2 ^ (2 * (k + 1) + m - 1) * 2)
        = (2 * (4 * (k + 1) - 1 + 2 * m)) *
            ((4 * (k + 1) + 2 * m - 3)‼ * 2 ^ (2 * (k + 1) + m - 1)) := by ring
      _ = (2 * (4 * (k + 1) - 1 + 2 * m)) *
            ((∏ i ∈ Finset.range m, 2 * (4 * (k + 1) - 1 + 2 * i)) *
              ((4 * (k + 1) - 3)‼ * 2 ^ (2 * (k + 1) - 1))) := by rw [ih]
      _ = ((∏ i ∈ Finset.range m, 2 * (4 * (k + 1) - 1 + 2 * i)) *
            (2 * (4 * (k + 1) - 1 + 2 * m))) *
            ((4 * (k + 1) - 3)‼ * 2 ^ (2 * (k + 1) - 1)) := by ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07911.main := by
  intro k m hkm
  rcases k with _ | k
  · have hm : 0 < m := by omega
    simp only [OMA.S_arxiv_2306_07911.attachmentCount, ↓reduceIte, mul_zero, zero_add,
      Nat.factorial_zero, zero_tsub, catalan_zero, mul_one, Nat.div_one]
    have h := doubleFactorial_two_mul_sub_one_mul_two_pow_eq (m - 1)
    rw [show m - 1 + 1 = m by omega] at h
    rw [show 2 * (m - 1) - 1 = 2 * m - 3 by omega] at h
    exact h.symm
  · simp only [OMA.S_arxiv_2306_07911.attachmentCount, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]
    have hbase := doubleFactorial_two_mul_sub_one_mul_two_pow_eq (2 * k + 1)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        show 2 * (2 * k + 1) - 1 = 4 * (k + 1) - 3 by omega,
        show 2 * k + 1 = 2 * (k + 1) - 1 by omega] at hbase
    have hnum := num_eq_prod_mul_base k m
    rw [hbase] at hnum
    have hden_pos : 0 < (2 * (k + 1))! * catalan (2 * (k + 1) - 1) := by
      rw [← hbase]
      exact Nat.mul_pos (Nat.doubleFactorial_pos _) (Nat.pow_pos (by omega))
    rw [hnum, Nat.mul_div_cancel _ hden_pos]
