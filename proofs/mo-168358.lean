import OMAStatements.S_mo_168358

open OMA.S_mo_168358

theorem OMA.solution : type_of% @OMA.S_mo_168358.main := by
  intro A _ _ w1 w2 x
  have two : (2 : A) = 0 := by
    exact_mod_cast CharP.cast_eq_zero A 2
  have pw : ∀ k : ℕ, ((1 + Polynomial.C x * Polynomial.X) ^ k).coeff 0 = 1 ∧
      ((1 + Polynomial.C x * Polynomial.X) ^ k).coeff 1 = (k : A) * x ∧
      ((1 + Polynomial.C x * Polynomial.X) ^ k).coeff 2 = (Nat.choose k 2 : A) * x ^ 2 := by
    intro k
    induction k with
    | zero => simp [Polynomial.coeff_one]
    | succ k ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      have e : (1 + Polynomial.C x * Polynomial.X) ^ (k + 1) =
          (1 + Polynomial.C x * Polynomial.X) ^ k +
            Polynomial.C x * ((1 + Polynomial.C x * Polynomial.X) ^ k * Polynomial.X) := by
        ring
      refine ⟨?_, ?_, ?_⟩
      · rw [e, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_zero, h0]
        ring
      · rw [e, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, h0, h1]
        push_cast
        ring
      · rw [e, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, h1, h2,
          Nat.choose_succ_succ' k 1, Nat.choose_one_right]
        push_cast
        ring
  have main : ∀ k : ℕ, SmithNormal A w1 w2 x k ↔
      w1 = (k : A) * x ∧ w2 = (Nat.choose (k + 1) 2 : A) * x ^ 2 := by
    intro k
    obtain ⟨h0, h1, h2⟩ := pw k
    have c1 : ∀ p : Polynomial A,
        ((1 + Polynomial.C w1 * Polynomial.X + Polynomial.C w2 * Polynomial.X ^ 2) * p).coeff 1 =
          p.coeff 1 + w1 * p.coeff 0 := by
      intro p
      simp [add_mul, mul_assoc, Polynomial.coeff_C_mul, pow_two, Polynomial.coeff_X_mul,
        Polynomial.coeff_X_mul_zero]
    have c2 : ∀ p : Polynomial A,
        ((1 + Polynomial.C w1 * Polynomial.X + Polynomial.C w2 * Polynomial.X ^ 2) * p).coeff 2 =
          p.coeff 2 + w1 * p.coeff 1 + w2 * p.coeff 0 := by
      intro p
      simp [add_mul, mul_assoc, Polynomial.coeff_C_mul, pow_two, Polynomial.coeff_X_mul,
        Polynomial.coeff_X_mul_zero]
    have ch : (Nat.choose (k + 1) 2 : A) = (k : A) + (Nat.choose k 2 : A) := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, Nat.cast_add]
    have sq : (k : A) * (k : A) = (k : A) := by
      have : ∀ m : ℕ, (m : A) * (m : A) = (m : A) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          push_cast
          linear_combination ih + (m : A) * two
      exact this k
    unfold SmithNormal
    rw [c1, c2, h0, h1, h2, ch]
    constructor
    · rintro ⟨a, b⟩
      have hw1 : w1 = (k : A) * x := by
        linear_combination a - (k : A) * x * two
      refine ⟨hw1, ?_⟩
      rw [hw1] at b
      linear_combination b - (x ^ 2) * sq - ((k : A) + (Nat.choose k 2 : A)) * x ^ 2 * two
        + (k : A) * x ^ 2 * two - (k : A) * x ^ 2 * two + (Nat.choose k 2 : A) * x ^ 2 * 0
    · rintro ⟨a, b⟩
      rw [a, b]
      constructor
      · linear_combination (k : A) * x * two
      · linear_combination (x ^ 2) * sq + ((k : A) + (Nat.choose k 2 : A)) * x ^ 2 * two
  have par : ∀ m q r : ℕ, m = 2 * q + r → (m : A) = (r : A) := by
    intro m q r h
    subst h
    push_cast
    rw [two]
    ring
  have ch : ∀ m q r : ℕ, m * (m - 1) / 2 = 2 * q + r → (Nat.choose m 2 : A) = (r : A) := by
    intro m q r h
    rw [Nat.choose_two_right]
    exact par _ q r h
  have half : ∀ a b : ℕ, a * b * 2 / 2 = a * b := fun a b => Nat.mul_div_cancel _ (by norm_num)
  refine ⟨main, fun j => ?_⟩
  have c1 : (Nat.choose (4 * j + 1 + 1) 2 : A) = ((1 : ℕ) : A) := by
    apply ch _ (4 * j * j + 3 * j) 1
    rw [show 4 * j + 1 + 1 - 1 = 4 * j + 1 by omega,
      show (4 * j + 1 + 1) * (4 * j + 1) = (2 * (4 * j * j + 3 * j) + 1) * 2 by ring]
    exact Nat.mul_div_cancel _ (by norm_num)
  have c2 : (Nat.choose (4 * j + 2 + 1) 2 : A) = ((1 : ℕ) : A) := by
    apply ch _ (4 * j * j + 5 * j + 1) 1
    rw [show 4 * j + 2 + 1 - 1 = 4 * j + 2 by omega,
      show (4 * j + 2 + 1) * (4 * j + 2) = (2 * (4 * j * j + 5 * j + 1) + 1) * 2 by ring]
    exact Nat.mul_div_cancel _ (by norm_num)
  have c3 : (Nat.choose (4 * j + 3 + 1) 2 : A) = ((0 : ℕ) : A) := by
    apply ch _ (4 * j * j + 7 * j + 3) 0
    rw [show 4 * j + 3 + 1 - 1 = 4 * j + 3 by omega,
      show (4 * j + 3 + 1) * (4 * j + 3) = (2 * (4 * j * j + 7 * j + 3) + 0) * 2 by ring]
    exact Nat.mul_div_cancel _ (by norm_num)
  have c4 : (Nat.choose (4 * j + 4 + 1) 2 : A) = ((0 : ℕ) : A) := by
    apply ch _ (4 * j * j + 9 * j + 5) 0
    rw [show 4 * j + 4 + 1 - 1 = 4 * j + 4 by omega,
      show (4 * j + 4 + 1) * (4 * j + 4) = (2 * (4 * j * j + 9 * j + 5) + 0) * 2 by ring]
    exact Nat.mul_div_cancel _ (by norm_num)
  have k1 : ((4 * j + 1 : ℕ) : A) = ((1 : ℕ) : A) := par _ (2 * j) 1 (by ring)
  have k2 : ((4 * j + 2 : ℕ) : A) = ((0 : ℕ) : A) := par _ (2 * j + 1) 0 (by ring)
  have k3 : ((4 * j + 3 : ℕ) : A) = ((1 : ℕ) : A) := par _ (2 * j + 1) 1 (by ring)
  have k4 : ((4 * j + 4 : ℕ) : A) = ((0 : ℕ) : A) := par _ (2 * j + 2) 0 (by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [main, c1, k1]
    simp
  · rw [main, c2, k2]
    simp
  · rw [main, c3, k3]
    simp
  · rw [main, c4, k4]
    simp
