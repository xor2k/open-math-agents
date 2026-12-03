import OMAStatements.S_mo_368214
import Mathlib

private lemma comm_pow_sub {A : Type*} [Ring A] [Algebra ℂ A] (Q P : A) (c : ℂ)
    (h : Q * P - P * Q = c • 1) :
    ∀ n : ℕ, Q ^ (n + 1) * P - P * Q ^ (n + 1) = ((n + 1 : ℂ) * c) • Q ^ n := by
  intro n
  induction n with
  | zero =>
    simpa using h
  | succ n ih =>
    have h1 : Q ^ (n + 2) * P - P * Q ^ (n + 2) =
        Q * (Q ^ (n + 1) * P - P * Q ^ (n + 1)) + (Q * P - P * Q) * Q ^ (n + 1) := by
      simp only [pow_succ']
      noncomm_ring
    rw [h1, ih, h, mul_smul_comm, smul_mul_assoc, one_mul, ← pow_succ', ← add_smul]
    congr 1
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_368214.main := by
  intro H _ _ _ _ Q P _ _ h
  have hpow : ∀ n : ℕ, Q ^ (n + 1) * P - P * Q ^ (n + 1) =
      ((n + 1 : ℂ) * Complex.I) • Q ^ n :=
    comm_pow_sub Q P Complex.I h
  have hne : ∀ n : ℕ, Q ^ n ≠ 0 := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      intro h0
      have h1 := hpow n
      rw [h0, zero_mul, mul_zero, sub_zero] at h1
      have h2 : ((n + 1 : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Nat.cast_add_one_ne_zero n) Complex.I_ne_zero
      exact ih ((smul_eq_zero.mp h1.symm).resolve_left h2)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖P‖ * ‖Q‖)
  have hnorm : ((N + 1 : ℕ) : ℝ) * ‖Q ^ N‖ ≤ 2 * ‖P‖ * ‖Q‖ * ‖Q ^ N‖ := by
    have h1 : ‖((N + 1 : ℂ) * Complex.I) • Q ^ N‖ = ((N + 1 : ℕ) : ℝ) * ‖Q ^ N‖ := by
      rw [norm_smul, norm_mul, Complex.norm_I, mul_one, ← Nat.cast_add_one,
        Complex.norm_natCast]
    rw [← h1, ← hpow N]
    calc ‖Q ^ (N + 1) * P - P * Q ^ (N + 1)‖
        ≤ ‖Q ^ (N + 1) * P‖ + ‖P * Q ^ (N + 1)‖ := norm_sub_le _ _
      _ ≤ ‖Q ^ (N + 1)‖ * ‖P‖ + ‖P‖ * ‖Q ^ (N + 1)‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖P‖ * ‖Q ^ (N + 1)‖ := by ring
      _ = 2 * ‖P‖ * ‖Q * Q ^ N‖ := by rw [pow_succ']
      _ ≤ 2 * ‖P‖ * (‖Q‖ * ‖Q ^ N‖) := by
          gcongr
          exact norm_mul_le _ _
      _ = 2 * ‖P‖ * ‖Q‖ * ‖Q ^ N‖ := by ring
  have hpos : 0 < ‖Q ^ N‖ := norm_pos_iff.mpr (hne N)
  have hle : ((N + 1 : ℕ) : ℝ) ≤ 2 * ‖P‖ * ‖Q‖ := le_of_mul_le_mul_right hnorm hpos
  push_cast at hle
  linarith
