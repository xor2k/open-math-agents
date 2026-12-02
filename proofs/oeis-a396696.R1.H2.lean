import OMAReductions.R_oeis_a396696_R1
import Mathlib

namespace OMA.R_oeis_a396696_R1

/-- Wilson's theorem paired with the last `t` factors of `(q - 1)!`. -/
private lemma factorial_pair_sq {q m t : ℕ} (hq : q.Prime) (hsum : m + t = q - 1) :
    ((m.factorial : ZMod q) * (t.factorial : ZMod q)) ^ 2 = 1 := by
  have ht : t ≤ q - 1 := by omega
  have hw : (m.factorial : ZMod q) * ((-1) ^ t * (t.factorial : ZMod q)) = -1 := by
    rw [← ZMod.cast_descFactorial (ht.trans (Nat.sub_le q 1)), ← Nat.cast_mul,
      show m = q - 1 - t by omega, Nat.factorial_mul_descFactorial ht]
    exact @ZMod.wilsons_lemma q ⟨hq⟩
  have hsign : ((-1 : ZMod q) ^ t) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm t 2, pow_mul, neg_one_sq, one_pow]
  have hw2 : ((m.factorial : ZMod q) * ((-1) ^ t * (t.factorial : ZMod q))) ^ 2 =
      (-1 : ZMod q) ^ 2 := congrArg (fun x : ZMod q => x ^ 2) hw
  simpa only [mul_pow, hsign, neg_one_sq, one_mul] using hw2

end OMA.R_oeis_a396696_R1

theorem OMA.solution : OMA.R_oeis_a396696_R1.H2 := by
  intro k p _ _ hlo _ _
  let s := p + 1 + k + 4
  let t := s.factorial + 1
  have hst : s ≤ t := (Nat.self_le_factorial s).trans (Nat.le_succ _)
  have hpt : p + 1 ≤ t := (show p + 1 ≤ s by dsimp [s]; omega).trans hst
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.succ_pos p) hpt
  -- The integer `(t! * k!)² / (p + 1)` is a multiple of `t!`.
  let F := t.factorial * (c * k.factorial ^ 2)
  have hcpos : 0 < c := by
    apply Nat.pos_of_ne_zero
    intro hc0
    simp [hc0, Nat.factorial_ne_zero] at hc
  have ht : 2 < t := (show 2 < s by dsimp [s]; omega).trans_le hst
  have hF : 2 < F :=
    (ht.trans_le (Nat.self_le_factorial t)).trans_le
      (Nat.le_mul_of_pos_right _ (mul_pos hcpos (pow_pos (Nat.factorial_pos k) 2)))
  obtain ⟨q, hq, hqF⟩ := Nat.exists_prime_and_dvd (n := F - 1) (by omega)
  have htq : t < q := by
    by_contra! hqt
    have hdiv : q ∣ F := dvd_mul_of_dvd_left (Nat.dvd_factorial hq.pos hqt) _
    have hone : q ∣ 1 := by
      have h := Nat.dvd_sub hdiv hqF
      rwa [show F - (F - 1) = 1 by omega] at h
    exact hq.ne_one (Nat.dvd_one.mp hone)
  -- The integers from `s! + 2` through `s! + s` are composite.
  have hgap : t + s - 1 < q := by
    by_contra! hsmall
    let j := q - s.factorial
    have hj : 2 ≤ j := by dsimp [j]; dsimp [t] at htq; omega
    have hjs : j ≤ s := by dsimp [j]; dsimp [t] at hsmall; omega
    have hqeq : s.factorial + j = q := by dsimp [j]; dsimp [t] at htq; omega
    have hjq : j ∣ q := by
      rw [← hqeq]
      exact Nat.dvd_add (Nat.dvd_factorial (by omega) hjs) (dvd_refl j)
    exact Nat.not_prime_of_dvd_of_lt hjq hj (by have := Nat.factorial_pos s; omega) hq
  let m := q - 1 - t
  have hsum : m + t = q - 1 := by dsimp [m]; omega
  have hsm : s ≤ m + 1 := by omega
  have hm : k < m := by dsimp [s] at hsm; omega
  have hm3 : 3 ≤ m := by dsimp [s] at hsm; omega
  let d := m.factorial / k.factorial
  have hdk : d * k.factorial = m.factorial :=
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial hm.le)
  have hFmod : (F : ZMod q) = 1 := by
    have h := (ZMod.natCast_eq_zero_iff (F - 1) q).mpr hqF
    rwa [Nat.cast_sub (by omega : 1 ≤ F), Nat.cast_one, sub_eq_zero] at h
  have hAF : (p + 1) * F = (t.factorial * k.factorial) ^ 2 := by
    dsimp [F]
    calc
      (p + 1) * (t.factorial * (c * k.factorial ^ 2)) =
          ((p + 1) * c) * t.factorial * k.factorial ^ 2 := by ring
      _ = (t.factorial * k.factorial) ^ 2 := by rw [← hc]; ring
  have hAmod : (p : ZMod q) + 1 = ((t.factorial : ZMod q) * (k.factorial : ZMod q)) ^ 2 := by
    have h := congrArg (fun x : ℕ => (x : ZMod q)) hAF
    push_cast at h
    simpa only [hFmod, mul_one] using h
  have hdkmod : (k.factorial : ZMod q) * (d : ZMod q) = (m.factorial : ZMod q) := by
    simpa only [Nat.cast_mul, mul_comm] using congrArg (fun x : ℕ => (x : ZMod q)) hdk
  have hvalue : (((p + 1) * d ^ 2 : ℕ) : ZMod q) = 1 := by
    push_cast
    rw [hAmod, ← mul_pow, mul_assoc, hdkmod, mul_comm]
    exact OMA.R_oeis_a396696_R1.factorial_pair_sq hq hsum
  -- The factorial gap gives `s ≤ m + 1`, so the predecessor is larger than `q`.
  have hlarge : m + 1 ≤ m.factorial := Nat.lt_factorial_self hm3
  have hqbound : q ≤ m.factorial ^ 2 + (m + 2) := calc
    q = s.factorial + (m + 2) := by dsimp [t] at hsum; omega
    _ ≤ (m + 1).factorial + (m + 2) := Nat.add_le_add_right (Nat.factorial_le hsm) _
    _ ≤ m.factorial ^ 2 + (m + 2) := by
      rw [Nat.factorial_succ, pow_two]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hlarge) _
  have hroom : m + 4 ≤ m.factorial ^ 2 := calc
    m + 4 ≤ 2 * m.factorial := by omega
    _ ≤ m.factorial ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (by omega)
  have hscale : 2 * m.factorial ^ 2 ≤ (p + 1) * d ^ 2 := calc
    2 * m.factorial ^ 2 = (2 * k.factorial ^ 2) * d ^ 2 := by rw [← hdk]; ring
    _ ≤ (p + 1) * d ^ 2 := Nat.mul_le_mul_right _ hlo
  have hproper : q < (p + 1) * d ^ 2 - 1 := by omega
  refine ⟨m, hm, Nat.not_prime_of_dvd_of_lt ?_ hq.two_le hproper⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub (by omega : 1 ≤ (p + 1) * d ^ 2), Nat.cast_one, hvalue, sub_self]
