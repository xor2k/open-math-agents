import OMAStatements.S_oeis_a010051
import Mathlib

open OMA.S_oeis_a010051

private theorem harmonic_factorial_succ (n : ℕ) :
    H (n + 1) = (n + 1) * H n + n.factorial := by
  unfold H
  rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Nat.factorial_succ,
    Nat.mul_div_cancel_left _ (Nat.succ_pos n), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
  exact Nat.mul_div_assoc _ (Nat.dvd_factorial hk₁ hk₂)

theorem OMA.solution : type_of% @OMA.S_oeis_a010051.main := by
  intro n hn
  rcases eq_or_ne n 1 with rfl | hn₁
  · simp only [a, Nat.not_prime_one, if_false, Nat.mod_one]
  have hn₂ : 2 ≤ n := by omega
  have hsucc : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hH : (H n : ZMod n) = ((n - 1).factorial : ZMod n) := by
    have h := harmonic_factorial_succ (n - 1)
    rw [hsucc] at h
    simp [h, Nat.cast_add, Nat.cast_mul]
  have hHsucc : (H (n + 1) : ZMod n) = ((n - 1).factorial : ZMod n) := by
    have hfac : n.factorial = n * (n - 1).factorial := by
      simpa only [hsucc] using Nat.factorial_succ (n - 1)
    rw [harmonic_factorial_succ, hfac]
    simp [Nat.cast_add, Nat.cast_mul, hH]
  have ha : a n < n := by
    unfold a
    split <;> omega
  refine (Nat.mod_eq_of_lt ha).symm.trans ?_
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  rw [Nat.cast_mul, hH, hHsucc]
  by_cases hp : n.Prime
  · simp [a, hp, (Nat.prime_iff_fac_equiv_neg_one hn₁).mp hp]
  · obtain ⟨d, e, hd, he, hde⟩ := (Nat.not_prime_iff_exists_mul_eq hn₂).mp hp
    have hdvd : d ∣ (n - 1).factorial :=
      Nat.dvd_factorial (Nat.pos_of_ne_zero (by rintro rfl; simp at hde; omega)) (by omega)
    have hevd : e ∣ (n - 1).factorial :=
      Nat.dvd_factorial (Nat.pos_of_ne_zero (by rintro rfl; simp at hde; omega)) (by omega)
    have hprod : n ∣ (n - 1).factorial * (n - 1).factorial := by
      simpa only [hde] using Nat.mul_dvd_mul hdvd hevd
    simpa [a, hp, Nat.cast_mul] using (ZMod.natCast_eq_zero_iff _ _).mpr hprod |>.symm
