import OMAStatements.S_mo_514799

open OMA.S_mo_514799

/-- Backward induction identifies each attainable bound with an inequality for the game value. -/
private theorem bounds_iff (z : ℤ) (k : ℕ) (a b : List ℕ) (p q : ℕ) :
    (lower z k a b p q ↔ z ≤ numerator k a b p q) ∧
    (upper z k a b p q ↔ numerator k a b p q ≤ z) := by
  induction k generalizing a b p q with
  | zero => simp only [lower, upper, numerator, iff_self, and_self]
  | succ k ih =>
    simp only [lower, upper, numerator, Finset.le_inf'_iff, Finset.le_sup'_iff,
      Finset.inf'_le_iff, Finset.sup'_le_iff,
      (fun a b p q => (ih a b p q).1), (fun a b p q => (ih a b p q).2),
      iff_self, and_self]

/-- All of p 0, ..., p (n - 1). -/
private def allN (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allN p n

/-- One of p 0, ..., p (n - 1). -/
private def anyN (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => p n || anyN p n

-- adapted from `allN_iff` in proofs/oeis-a183900.lean
private theorem allN_iff (p : ℕ → Bool) (n : ℕ) : allN p n = true ↔ ∀ v < n, p v = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    simp only [allN, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ v hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | rfl
      · exact h2 v h
      · exact h1
    · intro h
      exact ⟨h n (by omega), fun v hv => h v (by omega)⟩

-- adapted from `anyN_iff` in proofs/oeis-a183900.lean
private theorem anyN_iff (p : ℕ → Bool) (n : ℕ) : anyN p n = true ↔ ∃ v < n, p v = true := by
  induction n with
  | zero => simp [anyN]
  | succ n ih =>
    simp only [anyN, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨v, hv, h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨v, by omega, h⟩
    · rintro ⟨v, hv, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h' | rfl
      · exact Or.inr ⟨v, h', h⟩
      · exact Or.inl h

/-- A minimum clears a threshold when every branch clears it, and a maximum when any branch does. -/
private def clears (z : ℤ) : ℕ → List ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, a, b, _, _ => decide (z ≤ payoff a b)
  | 1, a, b, p, q => decide (z ≤ payoff (p :: a) (q :: b))
  | k + 2, a, b, p, q => allN (fun i =>
      anyN (fun j => clears z (k + 1) (i :: a) (j :: b) (p - i) (q - j)) (q + 1)) (p + 1)

private theorem clears_iff (z : ℤ) (k : ℕ) (a b : List ℕ) (p q : ℕ) :
    clears z k a b p q = true ↔ lower z k a b p q := by
  induction k generalizing a b p q with
  | zero => simp [clears, lower]
  | succ k ih =>
    cases k with
    | zero => simp [clears, lower, choices]
    | succ k => simp only [clears, lower, choices, allN_iff, anyN_iff, Finset.mem_range, ih]

/-- The second player can guarantee one unit of pair payoff with four faces summing to nine. -/
private theorem four_nine : numerator 4 [] [] 9 9 = 1 := by
  have threshold (z : ℤ) : clears z 4 [] [] 9 9 = true ↔ z ≤ numerator 4 [] [] 9 9 :=
    (clears_iff z 4 [] [] 9 9).trans (bounds_iff z 4 [] [] 9 9).1
  have hlo : 1 ≤ numerator 4 [] [] 9 9 := (threshold 1).mp (by decide +kernel)
  have h₂ : ¬ clears 2 4 [] [] 9 9 = true := by decide +kernel
  have hhi : ¬ 2 ≤ numerator 4 [] [] 9 9 := mt (threshold 2).mpr h₂
  omega

theorem OMA.solution : type_of% @OMA.S_mo_514799.main := by
  constructor
  · intro n m _ _
    have h := bounds_iff (numerator n [] [] m m) n [] [] m m
    exact ⟨h.1.mpr le_rfl, h.2.mpr le_rfl⟩
  · exact four_nine
