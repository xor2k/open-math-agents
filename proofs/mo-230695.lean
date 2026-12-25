import OMAStatements.S_mo_230695

namespace OMA.Proof_mo_230695

lemma comm_pow {A : Type} [Ring A] [Algebra ℂ A] (a b : A) (h : a * b - b * a = 1) (n : ℕ) :
    a * b ^ (n + 1) - b ^ (n + 1) * a = ((n : ℂ) + 1) • b ^ n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have e : a * b ^ (n + 1 + 1) - b ^ (n + 1 + 1) * a
        = (a * b ^ (n + 1) - b ^ (n + 1) * a) * b + b ^ (n + 1) * (a * b - b * a) := by
      rw [pow_succ b (n + 1)]
      noncomm_ring
    rw [e, ih, h, mul_one, smul_mul_assoc, ← pow_succ]
    push_cast
    rw [add_smul ((n : ℂ) + 1) 1, one_smul]

lemma no_heisenberg {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [Nontrivial A] (a b : A) :
    a * b - b * a ≠ 1 := by
  intro h1
  have hex : ∃ n, b ^ n = 0 := by
    by_contra hne
    push_neg at hne
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * ‖a‖ * ‖b‖)
    have e := comm_pow a b h1 n
    have hpos : 0 < ‖b ^ n‖ := norm_pos_iff.mpr (hne n)
    have hb : ‖b ^ (n + 1)‖ ≤ ‖b ^ n‖ * ‖b‖ := by
      rw [pow_succ]
      exact norm_mul_le _ _
    have hle : ‖((n : ℂ) + 1) • b ^ n‖ ≤ 2 * ‖a‖ * ‖b‖ * ‖b ^ n‖ := by
      rw [← e]
      have t1 : ‖a * b ^ (n + 1)‖ ≤ ‖a‖ * (‖b ^ n‖ * ‖b‖) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
      have t2 : ‖b ^ (n + 1) * a‖ ≤ (‖b ^ n‖ * ‖b‖) * ‖a‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      have t3 := norm_sub_le (a * b ^ (n + 1)) (b ^ (n + 1) * a)
      nlinarith
    have hn1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      have : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]
      push_cast
      ring
    rw [norm_smul, hn1] at hle
    nlinarith
  classical
  have hmin := @Nat.find_min _ _ hex
  have hspec := Nat.find_spec hex
  cases hk : Nat.find hex with
  | zero =>
    rw [hk, pow_zero] at hspec
    exact one_ne_zero hspec
  | succ m =>
    rw [hk] at hspec
    have e := comm_pow a b h1 m
    rw [hspec, mul_zero, zero_mul, sub_zero] at e
    have hm : b ^ m = 0 := by
      rcases smul_eq_zero.mp e.symm with h0 | h0
      · exfalso
        have hne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        exact hne h0
      · exact h0
    exact hmin (by rw [hk]; exact Nat.lt_succ_self m) hm

end OMA.Proof_mo_230695

open OMA.S_mo_230695 OMA.Proof_mo_230695 in
theorem OMA.solution : type_of% @OMA.S_mo_230695.main := by
  intro A _ _ _ a b c hc
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply no_heisenberg (c⁻¹ • a) b
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliY, pauliZ] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliY, pauliZ] <;> norm_num
