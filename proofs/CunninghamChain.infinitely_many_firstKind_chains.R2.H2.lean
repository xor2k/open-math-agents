import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R2
import Mathlib

/-! If an odd prime q divides 2^(2^r) + 1, then 2 has multiplicative order exactly 2^(r+1)
modulo q. If q also divided 2^i + 1 then 2^(2i) would be 1 modulo q, forcing 2^r ∣ i, which
is impossible for 0 < i < 2^r; the case i = 0 gives q = 2, impossible since 2^(2^r) + 1 is odd. -/

namespace CunninghamFermat

lemma two_ne_dvd (r : ℕ) : ¬ 2 ∣ 2 ^ (2 ^ r) + 1 := by
  have h : 2 ∣ 2 ^ (2 ^ r) := dvd_pow_self 2 (by positivity)
  omega

theorem key (r q : ℕ) (hq : q.Prime) (hdvd : q ∣ 2 ^ (2 ^ r) + 1)
    (i : ℕ) (hi : i < 2 ^ r) : ¬ q ∣ 2 ^ i + 1 := by
  intro hqi
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact two_ne_dvd r hdvd
  have hm1 : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod q) = 0 := by
      have : (2 : ZMod q) = 1 - (-1) := by ring
      push_cast
      rw [this, h, sub_self]
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
  have hA : (2 : ZMod q) ^ (2 ^ r) = -1 := by
    have : ((2 ^ (2 ^ r) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  have hB : (2 : ZMod q) ^ i = -1 := by
    have : ((2 ^ i + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqi
    push_cast at this
    exact eq_neg_of_add_eq_zero_left this
  have hord : orderOf (2 : ZMod q) = 2 ^ (r + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hA]; exact hm1
    · rw [pow_succ, pow_mul, hA]; norm_num
  have h2i : (2 : ZMod q) ^ (2 * i) = 1 := by
    rw [mul_comm, pow_mul, hB]; norm_num
  have hd : 2 ^ (r + 1) ∣ 2 * i := by
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one h2i
  rw [pow_succ, mul_comm] at hd
  have hd' : 2 ^ r ∣ i := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    have h' : q ∣ 2 := by simpa using hqi
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h')
  · have := Nat.le_of_dvd hpos hd'
    omega

end CunninghamFermat

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2.H2 := by
  intro r q hq hdvd i hi
  exact CunninghamFermat.key r q hq hdvd i hi
