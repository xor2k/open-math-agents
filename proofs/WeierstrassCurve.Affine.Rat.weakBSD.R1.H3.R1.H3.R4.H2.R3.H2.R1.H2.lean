import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1
import Mathlib

/-! A finite abelian group has no nonzero 2-torsion element that is divisible by every power of 2.
Take a preimage y of x under multiplication by 2^n, n = |A|. The order of y divides n and
2^(n+1), hence is a power of 2 at most n < 2^n, hence divides 2^n, so x = 2^n y = 0. -/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H2_R1.H2 := by
  intro A _ _ x hx hdiv
  have := Fintype.ofFinite A
  set n := Nat.card A with hn
  have hnpos : 0 < n := Nat.card_pos
  obtain ⟨y, hy⟩ := hdiv n
  have h1 : (2 ^ (n + 1)) • y = 0 := by
    rw [pow_succ, mul_comm, mul_smul, hy, hx]
  have hd1 : addOrderOf y ∣ 2 ^ (n + 1) := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h1
  have hd2 : addOrderOf y ∣ n := addOrderOf_dvd_natCard y
  obtain ⟨i, hi, hie⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd1
  have hle : addOrderOf y ≤ n := Nat.le_of_dvd hnpos hd2
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have hin : i ≤ n := by
    by_contra h
    push_neg at h
    have : 2 ^ n < 2 ^ i := Nat.pow_lt_pow_right (by norm_num) h
    omega
  have hd3 : addOrderOf y ∣ 2 ^ n := by
    rw [hie]; exact Nat.pow_dvd_pow 2 hin
  rw [← hy]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hd3
